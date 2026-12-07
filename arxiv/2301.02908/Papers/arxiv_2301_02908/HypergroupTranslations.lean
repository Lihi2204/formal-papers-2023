module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Ivkovic, Serap Oztop, Seyyed
   Mohammad Tabatabaie, "Dynamical properties and some classes of non-porous subsets",
   arXiv:2301.02908, https://arxiv.org/abs/2301.02908, DOI: https://doi.org/10.11650/tjm/231204.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.Hypergroup.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Papers.arxiv_2301_02908.LebesgueSpaces
public import Papers.arxiv_2301_02908.Porosity

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.UrysohnsLemma
import TauCeti.MeasureTheory.Measure.Support

/-!
# Hypergroup Translation Operators and Non-$\sigma$-Porosity of Non-Hypercyclic Vectors

This module formalizes Definition 3.7 (locally compact hypergroups and convolution evaluation
$f(x * y) := \int_K f \, d(\delta_x * \delta_y)$), Definition 3.8 (the sequence of weighted
hypergroup translation operators $\Lambda_n$ on $L^p(K, \mu)$, both on general locally compact
hypergroups with left Haar measure and on discrete hypergroups), formula (3.1) (the left Haar
measure on a discrete hypergroup $K$), Proposition 3.9, and Theorem 3.10 from Section 3 of
Ivković, Öztop, and Tabatabaie,
*Dynamical Properties and Some Classes of Non-porous Subsets of Lebesgue Spaces*
(`arXiv:2301.02908v1`). The discrete-group specializations and Corollaries 3.11–3.12 are
formalized in `Papers.arxiv_2301_02908.HypergroupCorollaries`.

## Main declarations

* `Papers.arxiv_2301_02908.hypergroupBorelEval`,
  `Papers.arxiv_2301_02908.hypergroupWeightEval`: Definition 3.7 and convolution evaluation
  $f(x * y) := \int_K f \, d(\delta_x * \delta_y)$ (lines 457–470).
* `Papers.arxiv_2301_02908.IsLeftHaarMeasureHypergroup`,
  `Papers.arxiv_2301_02908.lcHypergroupLeftTranslateLp`,
  `Papers.arxiv_2301_02908.lcHypergroupWeightedOperatorSeq`: general locally compact hypergroup
  form of Definition 3.8 (lines 480–484) for any regular left Haar measure $\mu$
  ($\delta_x * \mu = \mu$) and bounded continuous positive weight $w$.
* `Papers.arxiv_2301_02908.discreteHypergroupHaarWeight`,
  `Papers.arxiv_2301_02908.discreteHypergroupHaarMeasure`,
  `Papers.arxiv_2301_02908.one_le_discreteHypergroupHaarWeight`: formula (3.1) (lines 493–497).
* `Papers.arxiv_2301_02908.not_isSigmaLambdaPorous_gammaSetLpUniv_discreteHypergroup`,
  `Papers.arxiv_2301_02908.not_isSigmaPorous_gammaSetLpUniv_discreteHypergroup`: Proposition 3.9
  (lines 499–510).
* `Papers.arxiv_2301_02908.hypergroupWeightedOperatorSeq`: discrete-hypergroup form of
  Definition 3.8 (lines 480–484), defined via the discrete Jewett relation and $L^p$ translation
  boundedness.
* `Papers.arxiv_2301_02908.hypergroupInvProdWeight`,
  `Papers.arxiv_2301_02908.not_isSigmaPorous_nonHypercyclicVectors_hypergroupWeightedOperatorSeq`:
  Theorem 3.10 (lines 512–531).

## Source correspondence

* `main.tex`:
  * Definition 3.7 and convolution evaluation $f(x * y)$ (lines 457–470)
  * Definition 3.8 (lines 480–484)
  * Formula (3.1) (lines 493–497)
  * Proposition 3.9 (lines 499–510)
  * Theorem 3.10 (lines 512–531)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_02908

open Filter MeasureTheory Metric PaperLib Set Topology
open scoped ENNReal NNReal

/-! ### Definition 3.7 and Convolution Evaluation $f(x * y)$ -/

section ConvolutionEvaluation

variable {K : Type*} [TopologicalSpace K] [T2Space K] [LocallyCompactSpace K]
  [MeasurableSpace K] [BorelSpace K] [Hypergroup K]

/-- **Definition 3.7** (line 469): Convolution evaluation
$f(x * y) := \int_K f \, d(\delta_x * \delta_y)$ of a complex-valued function $f : K \to \mathbb{C}$
on a locally compact hypergroup $K$. -/
@[expose] noncomputable def hypergroupBorelEval (f : K → ℂ) (x y : K) : ℂ :=
  ∫ t, f t ∂(Hypergroup.conv x y : Measure K)

/-- Defining formula for `hypergroupBorelEval`. -/
theorem hypergroupBorelEval_def (f : K → ℂ) (x y : K) :
    hypergroupBorelEval f x y = ∫ t, f t ∂(Hypergroup.conv x y : Measure K) :=
  rfl

/-- Left unit law for `hypergroupBorelEval`: $f(e * x) = f(x)$. -/
@[simp, grind =]
theorem hypergroupBorelEval_idElem_left (f : K → ℂ) (x : K) :
    hypergroupBorelEval f Hypergroup.idElem x = f x := by
  rw [hypergroupBorelEval_def, Hypergroup.conv_idElem_left, integral_dirac]

/-- Right unit law for `hypergroupBorelEval`: $f(x * e) = f(x)$. -/
@[simp, grind =]
theorem hypergroupBorelEval_idElem_right (f : K → ℂ) (x : K) :
    hypergroupBorelEval f x Hypergroup.idElem = f x := by
  rw [hypergroupBorelEval_def, Hypergroup.conv_idElem_right, integral_dirac]

@[simp]
theorem hypergroupBorelEval_zero (x y : K) :
    hypergroupBorelEval (0 : K → ℂ) x y = 0 := by
  simp [hypergroupBorelEval_def]

theorem hypergroupBorelEval_smul (c : ℂ) (f : K → ℂ) (x y : K) :
    hypergroupBorelEval (c • f) x y = c * hypergroupBorelEval f x y := by
  rw [hypergroupBorelEval_def, hypergroupBorelEval_def]
  simpa [smul_eq_mul] using integral_smul c f (μ := (Hypergroup.conv x y : Measure K))

/-- **Definition 3.7** (lines 469, 482): Convolution evaluation
$w(x * y) := \int_K w \, d(\delta_x * \delta_y)$ of a real-valued weight function
$w : K \to \mathbb{R}$ on a locally compact hypergroup $K$. -/
@[expose] noncomputable def hypergroupWeightEval (w : K → ℝ) (x y : K) : ℝ :=
  ∫ t, w t ∂(Hypergroup.conv x y : Measure K)

/-- Defining formula for `hypergroupWeightEval`. -/
theorem hypergroupWeightEval_def (w : K → ℝ) (x y : K) :
    hypergroupWeightEval w x y = ∫ t, w t ∂(Hypergroup.conv x y : Measure K) :=
  rfl

/-- Left unit law for `hypergroupWeightEval`: $w(e * x) = w(x)$. -/
@[simp, grind =]
theorem hypergroupWeightEval_idElem_left (w : K → ℝ) (x : K) :
    hypergroupWeightEval w Hypergroup.idElem x = w x := by
  rw [hypergroupWeightEval_def, Hypergroup.conv_idElem_left, integral_dirac]

/-- Right unit law for `hypergroupWeightEval`: $w(x * e) = w(x)$. -/
@[simp, grind =]
theorem hypergroupWeightEval_idElem_right (w : K → ℝ) (x : K) :
    hypergroupWeightEval w x Hypergroup.idElem = w x := by
  rw [hypergroupWeightEval_def, Hypergroup.conv_idElem_right, integral_dirac]

/-- Nonnegativity of `hypergroupWeightEval` for a nonnegative weight $w$. -/
theorem hypergroupWeightEval_nonneg {w : K → ℝ} (hw : ∀ x : K, 0 ≤ w x) (x y : K) :
    0 ≤ hypergroupWeightEval w x y :=
  integral_nonneg hw

end ConvolutionEvaluation

/-! ### Formula (3.1) and Proposition 3.9 -/

section DiscreteHypergroupHaar

variable {K : Type*} [TopologicalSpace K] [T2Space K] [LocallyCompactSpace K]
  [DiscreteTopology K] [MeasurableSpace K] [BorelSpace K] [Hypergroup K]

/-- Formula (3.1) (line 495): the left Haar weight
$\mu(\{x\}) := ((\delta_x * \delta_{x^-})(\{e\}))^{-1}$ on a discrete hypergroup $K$. -/
@[expose] noncomputable def discreteHypergroupHaarWeight (x : K) : ℝ :=
  (((Hypergroup.conv x (Hypergroup.inv x) : Measure K) {Hypergroup.idElem}).toReal)⁻¹

omit [DiscreteTopology K] in
/-- Defining formula for `discreteHypergroupHaarWeight`. -/
theorem discreteHypergroupHaarWeight_def (x : K) :
    discreteHypergroupHaarWeight x =
      (((Hypergroup.conv x (Hypergroup.inv x) : Measure K) {Hypergroup.idElem}).toReal)⁻¹ :=
  rfl

variable (K) in
/-- Formula (3.1) (lines 493–497): the left Haar measure on a discrete hypergroup $K$,
defined as the weighted point-mass measure with weights `discreteHypergroupHaarWeight`. -/
@[expose] noncomputable def discreteHypergroupHaarMeasure : Measure K :=
  weightedPointMeasure (discreteHypergroupHaarWeight (K := K))

omit [DiscreteTopology K] in
/-- Defining formula for `discreteHypergroupHaarMeasure`. -/
theorem discreteHypergroupHaarMeasure_def :
    discreteHypergroupHaarMeasure K =
      weightedPointMeasure (discreteHypergroupHaarWeight (K := K)) :=
  rfl

/-- For every $x \in K$, the identity singleton mass $(\delta_x * \delta_{x^-})(\{e\})$ is strictly
positive because $e \in \mathrm{supp}(\delta_x * \delta_{x^-})$ and $K$ is discrete. -/
theorem conv_self_idElem_pos (x : K) :
    0 < ((Hypergroup.conv x (Hypergroup.inv x) : Measure K) {Hypergroup.idElem}).toReal := by
  have hmem : Hypergroup.idElem ∈ (Hypergroup.conv x (Hypergroup.inv x) : Measure K).support :=
    Hypergroup.idElem_mem_support_conv_self x
  rw [Measure.mem_support_iff_measure_singleton_pos] at hmem
  exact ENNReal.toReal_pos hmem.ne' (measure_ne_top _ _)

omit [DiscreteTopology K] in
/-- For every $x \in K$, $(\delta_x * \delta_{x^-})(\{e\}) \le 1$ because
$\delta_x * \delta_{x^-}$ is a probability measure (line 508). -/
theorem conv_self_idElem_le_one (x : K) :
    ((Hypergroup.conv x (Hypergroup.inv x) : Measure K) {Hypergroup.idElem}).toReal ≤ 1 := by
  have hle : (Hypergroup.conv x (Hypergroup.inv x) : Measure K) {Hypergroup.idElem} ≤ 1 :=
    prob_le_one
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle

/-- Proof step of **Proposition 3.9** (lines 506–508): for every $x \in K$ in a discrete
hypergroup, $\mu(\{x\}) \ge 1$. -/
theorem one_le_discreteHypergroupHaarWeight (x : K) :
    1 ≤ discreteHypergroupHaarWeight x := by
  rw [discreteHypergroupHaarWeight_def, one_le_inv₀ (conv_self_idElem_pos x)]
  exact conv_self_idElem_le_one x

/-- For every $x \in K$, `discreteHypergroupHaarWeight x` is strictly positive. -/
theorem discreteHypergroupHaarWeight_pos (x : K) :
    0 < discreteHypergroupHaarWeight x :=
  zero_lt_one.trans_le (one_le_discreteHypergroupHaarWeight x)

/-- Singleton evaluation of `discreteHypergroupHaarMeasure K`. -/
@[simp]
theorem discreteHypergroupHaarMeasure_singleton (x : K) :
    discreteHypergroupHaarMeasure K {x} = ENNReal.ofReal (discreteHypergroupHaarWeight x) :=
  weightedPointMeasure_singleton _ x

/-- **Proposition 3.9** (lines 499–510): Let $K$ be a discrete hypergroup, $\mu$ be the left Haar
measure (3.1), and $1 \le p < \infty$. Then for each $g \in L^p(K, \mu)$, the set
$\{f \in L^p(K, \mu) : |f| \ge |g|\}$ is not $\sigma$-$\lambda$-porous for any $\lambda > 0$. -/
theorem not_isSigmaLambdaPorous_gammaSetLpUniv_discreteHypergroup {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (g : Lp ℂ p (discreteHypergroupHaarMeasure K)) {lam : ℝ} (hlam : 0 < lam) :
    ¬ IsSigmaLambdaPorous lam (gammaSetLpUniv p (discreteHypergroupHaarMeasure K) g) :=
  not_isSigmaLambdaPorous_gammaSetLpUniv_weightedPointMeasure hp
    one_le_discreteHypergroupHaarWeight g hlam

/-- **Proposition 3.9** (lines 499–510): For each $g \in L^p(K, \mu)$ on a discrete hypergroup $K$
($1 \le p < \infty$), $\{f \in L^p(K, \mu) : |f| \ge |g|\}$ is not $\sigma$-porous in
$L^p(K, \mu)$. -/
theorem not_isSigmaPorous_gammaSetLpUniv_discreteHypergroup {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (g : Lp ℂ p (discreteHypergroupHaarMeasure K)) :
    ¬ IsSigmaPorous (gammaSetLpUniv p (discreteHypergroupHaarMeasure K) g) :=
  not_isSigmaPorous_gammaSetLpUniv_weightedPointMeasure hp
    one_le_discreteHypergroupHaarWeight g

end DiscreteHypergroupHaar

/-! ### Discrete Jewett Relation and Definition 3.8 -/

section DiscreteHypergroupOperators

variable {K : Type*} [TopologicalSpace K] [T2Space K] [LocallyCompactSpace K]
  [DiscreteTopology K] [MeasurableSpace K] [BorelSpace K] [Hypergroup K]

/-- On a discrete space with positive point weights $\varphi(x) > 0$, a property holds
`weightedPointMeasure φ`-almost everywhere if and only if it holds for all $x$. -/
theorem ae_weightedPointMeasure_iff {Ω : Type*} [TopologicalSpace Ω] [DiscreteTopology Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {φ : Ω → ℝ} (hφ : ∀ x : Ω, 0 < φ x) {P : Ω → Prop} :
    (∀ᵐ x ∂(weightedPointMeasure φ), P x) ↔ ∀ x : Ω, P x := by
  constructor
  · intro h x
    by_contra hx
    have h0 : weightedPointMeasure φ {x} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr hx) h
    rw [weightedPointMeasure_singleton, ENNReal.ofReal_eq_zero] at h0
    exact not_le_of_gt (hφ x) h0
  · exact Eventually.of_forall

/-- On any measurable space with measurable singletons, a property holds `Measure.count`-almost
everywhere if and only if it holds for every point. -/
theorem ae_count_iff_forall {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {P : Ω → Prop} :
    (∀ᵐ x ∂(Measure.count : Measure Ω), P x) ↔ ∀ x : Ω, P x := by
  constructor
  · intro h x
    by_contra hx
    have h0 : (Measure.count : Measure Ω) {x} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr hx) h
    simp at h0
  · exact Eventually.of_forall

/-- Every function on a discrete hypergroup $K$ into a second-countable normed space is integrable
against each point-mass convolution `Hypergroup.conv x y`, because the support of
`Hypergroup.conv x y` is compact (hence finite) and conull. -/
private lemma integrable_conv_of_discrete {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] (f : K → E) (x y : K) :
    Integrable f (Hypergroup.conv x y : Measure K) := by
  obtain ⟨C, hC⟩ := (Hypergroup.isCompact_support_conv x y).exists_bound_of_continuousOn
    (continuous_of_discreteTopology (f := f)).continuousOn
  exact Integrable.of_bound (continuous_of_discreteTopology (f := f)).aestronglyMeasurable C
    ((Hypergroup.ae_mem_support_conv x y).mono fun t ht ↦ hC t ht)

theorem hypergroupBorelEval_add (f g : K → ℂ) (x y : K) :
    hypergroupBorelEval (f + g) x y =
      hypergroupBorelEval f x y + hypergroupBorelEval g x y := by
  rw [hypergroupBorelEval_def, hypergroupBorelEval_def, hypergroupBorelEval_def]
  exact integral_add (integrable_conv_of_discrete f x y) (integrable_conv_of_discrete g x y)

/-- Upper bound for `hypergroupWeightEval` by the supremum bound $M$ of $w$. -/
theorem hypergroupWeightEval_le {w : K → ℝ} {M : ℝ} (hw : ∀ x : K, w x ≤ M) (x y : K) :
    hypergroupWeightEval w x y ≤ M := by
  rw [hypergroupWeightEval_def]
  calc
    ∫ t, w t ∂(Hypergroup.conv x y : Measure K)
      ≤ ∫ _, M ∂(Hypergroup.conv x y : Measure K) :=
        integral_mono (integrable_conv_of_discrete w x y) (integrable_const M) hw
    _ = M := by simp [Measure.real]

/-- Finite support `Finset` of `Hypergroup.conv a b` on a discrete hypergroup $K$. -/
private noncomputable def convSupportFinset (a b : K) : Finset K :=
  (Hypergroup.isCompact_support_conv a b).finite_of_discrete.toFinset

private lemma mem_convSupportFinset_iff (a b c : K) :
    c ∈ convSupportFinset a b ↔ c ∈ (Hypergroup.conv a b : Measure K).support :=
  Set.Finite.mem_toFinset _

/-- Finite-sum representation of `hypergroupBorelEval` over any `Finset K` containing the support
of `Hypergroup.conv a b`. -/
private lemma hypergroupBorelEval_eq_sum_of_subset (f : K → ℂ) (a b : K) {S : Finset K}
    (hS : convSupportFinset a b ⊆ S) :
    hypergroupBorelEval f a b =
      ∑ c ∈ S, ((Hypergroup.conv a b : Measure K).real {c} : ℂ) * f c := by
  have hae : ∀ᵐ t ∂(Hypergroup.conv a b : Measure K), t ∈ (S : Set K) := by
    refine (Hypergroup.ae_mem_support_conv a b).mono fun t ht ↦ ?_
    exact Finset.mem_coe.mpr (hS ((mem_convSupportFinset_iff a b t).mpr ht))
  have h1 : ∫ t, f t ∂(Hypergroup.conv a b : Measure K) =
      ∫ t in (S : Set K), f t ∂(Hypergroup.conv a b : Measure K) := by
    rw [Measure.restrict_eq_self_of_ae_mem hae]
  rw [hypergroupBorelEval_def, h1,
    setIntegral_finset S (integrable_conv_of_discrete f a b).integrableOn]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Complex.real_smul]

/-- For every $a, b \in K$, the singleton masses of `Hypergroup.conv a b` over
`convSupportFinset a b` sum to $1$. -/
private lemma sum_convSupportFinset_real_singleton (a b : K) :
    ∑ c ∈ convSupportFinset a b, (Hypergroup.conv a b : Measure K).real {c} = 1 := by
  have h1 := hypergroupBorelEval_eq_sum_of_subset (fun _ ↦ (1 : ℂ)) a b Finset.Subset.rfl
  rw [hypergroupBorelEval_def] at h1
  have h2 : ∫ _ : K, (1 : ℂ) ∂(Hypergroup.conv a b : Measure K) = 1 := by
    simp [Measure.real]
  rw [h2] at h1
  have h3 : (1 : ℂ) = ((∑ c ∈ convSupportFinset a b,
      (Hypergroup.conv a b : Measure K).real {c} : ℝ) : ℂ) := by
    simpa using h1
  exact_mod_cast h3.symm

/-- For any finite subset $B \subseteq K$, the sum of singleton masses of `Hypergroup.conv a b`
over $B$ is at most $1$. -/
private lemma sum_conv_real_singleton_le_one (a b : K) (B : Finset K) :
    ∑ c ∈ B, (Hypergroup.conv a b : Measure K).real {c} ≤ 1 := by
  have hle : ∑ c ∈ B, (Hypergroup.conv a b : Measure K) {c} ≤ 1 := by
    rw [← measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun x _ ↦ measurableSet_singleton x)]
    exact prob_le_one
  have htop : ∀ c ∈ B, (Hypergroup.conv a b : Measure K) {c} ≠ ⊤ :=
    fun c _ ↦ measure_ne_top _ _
  have htoReal := ENNReal.toReal_mono ENNReal.one_ne_top hle
  rwa [ENNReal.toReal_sum htop, ENNReal.toReal_one] at htoReal

/-- Jensen's inequality for `hypergroupBorelEval` on a discrete hypergroup: for $q \ge 1$ and any
finite set $S \supseteq \mathrm{supp}(\delta_a * \delta_b)$,
$|f(a * b)|^q \le \sum_{c \in S} (\delta_a * \delta_b)(\{c\}) |f(c)|^q$. -/
private lemma rpow_norm_hypergroupBorelEval_le_sum (f : K → ℂ) (a b : K) {q : ℝ} (hq : 1 ≤ q)
    {S : Finset K} (hS : convSupportFinset a b ⊆ S) :
    ‖hypergroupBorelEval f a b‖ ^ q ≤
      ∑ c ∈ S, (Hypergroup.conv a b : Measure K).real {c} * ‖f c‖ ^ q := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  let S₀ := convSupportFinset a b
  have hnorm : ‖hypergroupBorelEval f a b‖ ≤
      ∑ c ∈ S₀, (Hypergroup.conv a b : Measure K).real {c} * ‖f c‖ := by
    rw [hypergroupBorelEval_eq_sum_of_subset f a b Finset.Subset.rfl]
    refine (norm_sum_le S₀ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg]
  have hrpow1 : ‖hypergroupBorelEval f a b‖ ^ q ≤
      (∑ c ∈ S₀, (Hypergroup.conv a b : Measure K).real {c} * ‖f c‖) ^ q :=
    Real.rpow_le_rpow (norm_nonneg _) hnorm hq0
  have hjensen : (∑ c ∈ S₀, (Hypergroup.conv a b : Measure K).real {c} * ‖f c‖) ^ q ≤
      ∑ c ∈ S₀, (Hypergroup.conv a b : Measure K).real {c} * ‖f c‖ ^ q := by
    have hconv := (convexOn_rpow hq).map_sum_le (t := S₀)
      (w := fun c ↦ (Hypergroup.conv a b : Measure K).real {c})
      (p := fun c ↦ ‖f c‖) (fun c _ ↦ measureReal_nonneg)
      (sum_convSupportFinset_real_singleton a b)
      (fun c _ ↦ Set.mem_Ici.mpr (norm_nonneg (f c)))
    simpa [smul_eq_mul] using hconv
  have hsub : ∑ c ∈ S₀, (Hypergroup.conv a b : Measure K).real {c} * ‖f c‖ ^ q ≤
      ∑ c ∈ S, (Hypergroup.conv a b : Measure K).real {c} * ‖f c‖ ^ q :=
    Finset.sum_le_sum_of_subset_of_nonneg hS fun c _ _ ↦
      mul_nonneg measureReal_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
  exact (hrpow1.trans hjensen).trans hsub

/-- First discrete Jewett identity from associativity of convolution with $\chi_{\{e\}}$:
$(\delta_a * \delta_b)(\{c\}) (\delta_c * \delta_{c^-})(\{e\}) =
 (\delta_b * \delta_{c^-})(\{a^-\}) (\delta_a * \delta_{a^-})(\{e\})$. -/
private lemma conv_real_singleton_mul_idElem (a b c : K) :
    (Hypergroup.conv a b : Measure K).real {c} *
        (Hypergroup.conv c (Hypergroup.inv c) : Measure K).real {Hypergroup.idElem} =
      (Hypergroup.conv b (Hypergroup.inv c) : Measure K).real {Hypergroup.inv a} *
        (Hypergroup.conv a (Hypergroup.inv a) : Measure K).real {Hypergroup.idElem} := by
  let h₀ : C(K, ℂ) :=
    ⟨Set.indicator {Hypergroup.idElem} (fun _ ↦ (1 : ℂ)), continuous_of_discreteTopology⟩
  have heval : ∀ x y : K, ∫ u, h₀ u ∂(Hypergroup.conv x y : Measure K) =
      ((Hypergroup.conv x y : Measure K).real {Hypergroup.idElem} : ℂ) := by
    intro x y
    change ∫ u, Set.indicator {Hypergroup.idElem} (fun _ ↦ (1 : ℂ)) u
      ∂(Hypergroup.conv x y : Measure K) = _
    rw [integral_indicator_const (1 : ℂ) (measurableSet_singleton Hypergroup.idElem),
      Complex.real_smul, mul_one]
  have hzero : ∀ x y : K, x ≠ Hypergroup.inv y →
      (Hypergroup.conv x y : Measure K).real {Hypergroup.idElem} = 0 := by
    intro x y hxy
    have hnot : Hypergroup.idElem ∉ (Hypergroup.conv x y : Measure K).support := by
      intro hmem
      have h1 : Hypergroup.idElem ∈
          (Hypergroup.conv (Hypergroup.inv (Hypergroup.inv x)) y : Measure K).support := by
        simpa [Hypergroup.inv_inv] using hmem
      rw [Hypergroup.idElem_mem_support_inv_conv_iff] at h1
      exact hxy ((Hypergroup.inv_eq_iff x y).mp h1)
    rw [Measure.mem_support_iff_measure_singleton_pos, not_lt, nonpos_iff_eq_zero] at hnot
    simp [Measure.real, hnot]
  have hL_fun : (fun t : K ↦ ∫ u, h₀ u ∂(Hypergroup.conv t (Hypergroup.inv c) : Measure K)) =
      Set.indicator {c}
        (fun _ ↦ ((Hypergroup.conv c (Hypergroup.inv c) : Measure K).real
          {Hypergroup.idElem} : ℂ)) := by
    ext t
    rw [heval]
    by_cases htc : t = c
    · subst htc
      simp
    · rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr htc),
        hzero t (Hypergroup.inv c) (by simpa using htc), Complex.ofReal_zero]
  have hR_fun : (fun s : K ↦ ∫ u, h₀ u ∂(Hypergroup.conv a s : Measure K)) =
      Set.indicator {Hypergroup.inv a}
        (fun _ ↦ ((Hypergroup.conv a (Hypergroup.inv a) : Measure K).real
          {Hypergroup.idElem} : ℂ)) := by
    ext s
    rw [heval]
    by_cases hsa : s = Hypergroup.inv a
    · subst hsa
      simp
    · have has : a ≠ Hypergroup.inv s := by
        intro h
        apply hsa
        rw [h, Hypergroup.inv_inv]
      rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hsa),
        hzero a s has, Complex.ofReal_zero]
  have hassoc := Hypergroup.conv_assoc_integral h₀ a b (Hypergroup.inv c)
  rw [hL_fun, hR_fun, integral_indicator_const _ (measurableSet_singleton c),
    integral_indicator_const _ (measurableSet_singleton (Hypergroup.inv a)),
    Complex.real_smul, Complex.real_smul] at hassoc
  exact_mod_cast hassoc

/-- Involution symmetry for singleton convolution masses on a discrete hypergroup $K$. -/
private lemma conv_real_singleton_inv (x y z : K) :
    (Hypergroup.conv (Hypergroup.inv x) (Hypergroup.inv y) : Measure K).real
        {Hypergroup.inv z} =
      (Hypergroup.conv y x : Measure K).real {z} := by
  have hpre : Hypergroup.inv ⁻¹' ({Hypergroup.inv z} : Set K) = {z} := by
    ext t
    simp [Hypergroup.inv_inj]
  rw [Measure.real, Measure.real, Hypergroup.conv_inv,
    Measure.map_apply Hypergroup.continuous_inv.measurable (measurableSet_singleton _), hpre]

/-- Discrete Jewett left-Haar reciprocity relation (Jewett, Theorem 7.1A):
$(\delta_a * \delta_b)(\{c\}) \mu(\{b\}) =
 \frac{\mu(\{a^-\})}{\mu(\{a\})} (\delta_{a^-} * \delta_c)(\{b\}) \mu(\{c\})$. -/
theorem conv_real_singleton_mul_discreteHypergroupHaarWeight (a b c : K) :
    (Hypergroup.conv a b : Measure K).real {c} * discreteHypergroupHaarWeight b =
      (discreteHypergroupHaarWeight (Hypergroup.inv a) / discreteHypergroupHaarWeight a) *
        (Hypergroup.conv (Hypergroup.inv a) c : Measure K).real {b} *
        discreteHypergroupHaarWeight c := by
  have h1 := conv_real_singleton_mul_idElem a b c
  have h2 := conv_real_singleton_mul_idElem b (Hypergroup.inv c) (Hypergroup.inv a)
  rw [Hypergroup.inv_inv] at h2
  have h3 : (Hypergroup.conv (Hypergroup.inv c) a : Measure K).real {Hypergroup.inv b} =
      (Hypergroup.conv (Hypergroup.inv a) c : Measure K).real {b} := by
    have := conv_real_singleton_inv c (Hypergroup.inv a) b
    simpa [Hypergroup.inv_inv] using this
  rw [h3] at h2
  have hpos_a : 0 < (Hypergroup.conv a (Hypergroup.inv a) : Measure K).real
      {Hypergroup.idElem} := conv_self_idElem_pos a
  have hpos_ia : 0 < (Hypergroup.conv (Hypergroup.inv a) a : Measure K).real
      {Hypergroup.idElem} := by
    have h := conv_self_idElem_pos (Hypergroup.inv a)
    rwa [Hypergroup.inv_inv] at h
  have hpos_b : 0 < (Hypergroup.conv b (Hypergroup.inv b) : Measure K).real
      {Hypergroup.idElem} := conv_self_idElem_pos b
  have hpos_c : 0 < (Hypergroup.conv c (Hypergroup.inv c) : Measure K).real
      {Hypergroup.idElem} := conv_self_idElem_pos c
  simp only [discreteHypergroupHaarWeight_def, Hypergroup.inv_inv, ← measureReal_def]
  have hne_a := hpos_a.ne'
  have hne_ia := hpos_ia.ne'
  have hne_b := hpos_b.ne'
  have hne_c := hpos_c.ne'
  field_simp
  nlinarith

/-- For every $a \in K$ and $f \in L^p(K, \mu)$ ($1 \le p < \infty$), the hypergroup-translated
function $x \mapsto f(a * x)$ belongs to $L^p(K, \mu)$ with `eLpNorm` bounded by
$(\mu(\{a^-\}) / \mu(\{a\}))^{1/p} \|f\|_p$. -/
theorem memLp_hypergroupBorelEval {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (a : K)
    {f : K → ℂ} (hf : MemLp f p (discreteHypergroupHaarMeasure K)) :
    MemLp (fun x ↦ hypergroupBorelEval f a x) p (discreteHypergroupHaarMeasure K) ∧
      eLpNorm (fun x ↦ hypergroupBorelEval f a x) p (discreteHypergroupHaarMeasure K) ≤
        ENNReal.ofReal
          ((discreteHypergroupHaarWeight (Hypergroup.inv a) /
            discreteHypergroupHaarWeight a) ^ (1 / p.toReal)) *
          eLpNorm f p (discreteHypergroupHaarMeasure K) := by
  classical
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le Fact.out)
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hp_ge1 : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  let w_H := discreteHypergroupHaarWeight (K := K)
  let C_a : ℝ := w_H (Hypergroup.inv a) / w_H a
  have hC_pos : 0 < C_a :=
    div_pos (discreteHypergroupHaarWeight_pos _) (discreteHypergroupHaarWeight_pos _)
  have hlin : ∀ g : K → ℂ,
      ∫⁻ x, ‖g x‖ₑ ^ p.toReal ∂(discreteHypergroupHaarMeasure K) =
        ∑' x : K, ENNReal.ofReal (w_H x) * ‖g x‖ₑ ^ p.toReal := by
    intro g
    rw [discreteHypergroupHaarMeasure_def, weightedPointMeasure_def,
      lintegral_withDensity_eq_lintegral_mul _ continuous_of_discreteTopology.measurable
        continuous_of_discreteTopology.measurable,
      lintegral_count]
    rfl
  have htsum_le :
      (∑' b : K, ENNReal.ofReal (w_H b) * ‖hypergroupBorelEval f a b‖ₑ ^ p.toReal) ≤
        ENNReal.ofReal C_a *
          ∑' c : K, ENNReal.ofReal (w_H c) * ‖f c‖ₑ ^ p.toReal := by
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun B ↦ ?_
    let S : Finset K := B.biUnion (fun b ↦ convSupportFinset a b)
    have hB_real :
        ∑ b ∈ B, w_H b * ‖hypergroupBorelEval f a b‖ ^ p.toReal ≤
          C_a * ∑ c ∈ S, w_H c * ‖f c‖ ^ p.toReal := by
      calc
        ∑ b ∈ B, w_H b * ‖hypergroupBorelEval f a b‖ ^ p.toReal
          ≤ ∑ b ∈ B, w_H b *
              ∑ c ∈ S, (Hypergroup.conv a b : Measure K).real {c} * ‖f c‖ ^ p.toReal := by
            refine Finset.sum_le_sum fun b hb ↦ mul_le_mul_of_nonneg_left ?_
              (discreteHypergroupHaarWeight_pos b).le
            exact rpow_norm_hypergroupBorelEval_le_sum f a b hp_ge1
              (Finset.subset_biUnion_of_mem (fun x ↦ convSupportFinset a x) hb)
        _ = ∑ b ∈ B, ∑ c ∈ S,
              ((Hypergroup.conv a b : Measure K).real {c} * w_H b) * ‖f c‖ ^ p.toReal := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ ↦ by ring
        _ = ∑ b ∈ B, ∑ c ∈ S,
              (C_a * (Hypergroup.conv (Hypergroup.inv a) c : Measure K).real {b} * w_H c) *
                ‖f c‖ ^ p.toReal := by
            refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
            rw [conv_real_singleton_mul_discreteHypergroupHaarWeight a b c]
        _ = ∑ c ∈ S, C_a *
              (∑ b ∈ B, (Hypergroup.conv (Hypergroup.inv a) c : Measure K).real {b}) *
              (w_H c * ‖f c‖ ^ p.toReal) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            have h1 : (C_a *
                ∑ b ∈ B, (Hypergroup.conv (Hypergroup.inv a) c : Measure K).real {b}) *
                (w_H c * ‖f c‖ ^ p.toReal) =
                ∑ b ∈ B,
                  (C_a * (Hypergroup.conv (Hypergroup.inv a) c : Measure K).real {b} * w_H c) *
                    ‖f c‖ ^ p.toReal := by
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun b _ ↦ by ring
            exact h1.symm
        _ ≤ ∑ c ∈ S, C_a * 1 * (w_H c * ‖f c‖ ^ p.toReal) := by
            refine Finset.sum_le_sum fun c _ ↦ ?_
            refine mul_le_mul_of_nonneg_right ?_
              (mul_nonneg (discreteHypergroupHaarWeight_pos c).le
                (Real.rpow_nonneg (norm_nonneg _) _))
            exact mul_le_mul_of_nonneg_left
              (sum_conv_real_singleton_le_one (Hypergroup.inv a) c B) hC_pos.le
        _ = C_a * ∑ c ∈ S, w_H c * ‖f c‖ ^ p.toReal := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ ↦ by ring
    have hterm_eq : ∀ (g : K → ℂ) (x : K),
        ENNReal.ofReal (w_H x) * ‖g x‖ₑ ^ p.toReal =
          ENNReal.ofReal (w_H x * ‖g x‖ ^ p.toReal) := by
      intro g x
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le,
        ← ENNReal.ofReal_mul (discreteHypergroupHaarWeight_pos x).le]
    calc
      ∑ b ∈ B, ENNReal.ofReal (w_H b) * ‖hypergroupBorelEval f a b‖ₑ ^ p.toReal
        = ENNReal.ofReal (∑ b ∈ B, w_H b * ‖hypergroupBorelEval f a b‖ ^ p.toReal) := by
          simp_rw [hterm_eq]
          rw [ENNReal.ofReal_sum_of_nonneg fun b _ ↦
            mul_nonneg (discreteHypergroupHaarWeight_pos b).le
              (Real.rpow_nonneg (norm_nonneg _) _)]
      _ ≤ ENNReal.ofReal (C_a * ∑ c ∈ S, w_H c * ‖f c‖ ^ p.toReal) :=
          ENNReal.ofReal_le_ofReal hB_real
      _ = ENNReal.ofReal C_a *
            ∑ c ∈ S, ENNReal.ofReal (w_H c) * ‖f c‖ₑ ^ p.toReal := by
          rw [ENNReal.ofReal_mul hC_pos.le,
            ENNReal.ofReal_sum_of_nonneg fun c _ ↦
              mul_nonneg (discreteHypergroupHaarWeight_pos c).le
                (Real.rpow_nonneg (norm_nonneg _) _)]
          congr 1
          exact Finset.sum_congr rfl fun c _ ↦ (hterm_eq f c).symm
      _ ≤ ENNReal.ofReal C_a *
            ∑' c : K, ENNReal.ofReal (w_H c) * ‖f c‖ₑ ^ p.toReal := by
          gcongr
          exact sum_le_tsum S
  have heLp_le :
      eLpNorm (fun x ↦ hypergroupBorelEval f a x) p (discreteHypergroupHaarMeasure K) ≤
        ENNReal.ofReal (C_a ^ (1 / p.toReal)) *
          eLpNorm f p (discreteHypergroupHaarMeasure K) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp
        continuous_of_discreteTopology.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hf.aestronglyMeasurable,
      hlin, hlin]
    have hrpow := ENNReal.rpow_le_rpow htsum_le (one_div_nonneg.mpr hp_pos.le)
    rwa [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_pos.le),
      ENNReal.ofReal_rpow_of_nonneg hC_pos.le (one_div_nonneg.mpr hp_pos.le)] at hrpow
  refine ⟨?_, heLp_le⟩
  exact lt_of_le_of_lt heLp_le (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)

/-- For a sequence $a : \mathbb{N} \to K$, a bounded positive weight $w : K \to \mathbb{R}$, and
$n \in \mathbb{N}$, the pointwise action of $\Lambda_{n+1}$ (Definition 3.8, line 482):
$(\Lambda_{n+1} f)(x) := (\prod_{k=0}^n w(a_k * x)) f(a_{n+1} * x)$. -/
noncomputable def hypergroupWeightedStepFn (a : ℕ → K) (w : K → ℝ) (n : ℕ)
    (f : K → ℂ) (x : K) : ℂ :=
  ((∏ k ∈ Finset.range (n + 1), hypergroupWeightEval w (a k) x : ℝ) : ℂ) *
    hypergroupBorelEval f (a (n + 1)) x

/-- If $f \in L^p(K, \mu)$ ($1 \le p < \infty$), then `hypergroupWeightedStepFn a w n f` belongs
to $L^p(K, \mu)$. -/
theorem memLp_hypergroupWeightedStepFn {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (a : ℕ → K) (w : K → ℝ) (hw_pos : ∀ x : K, 0 < w x)
    (hw_bdd : ∃ M : ℝ, ∀ x : K, w x ≤ M) (n : ℕ)
    {f : K → ℂ} (hf : MemLp f p (discreteHypergroupHaarMeasure K)) :
    MemLp (hypergroupWeightedStepFn a w n f) p (discreteHypergroupHaarMeasure K) := by
  rcases hw_bdd with ⟨M, hM⟩
  have hM_pos : 0 ≤ M := (hw_pos (Hypergroup.idElem : K)).le.trans (hM _)
  have htr := (memLp_hypergroupBorelEval hp (a (n + 1)) hf).1
  have hle : eLpNorm (hypergroupWeightedStepFn a w n f) p (discreteHypergroupHaarMeasure K) ≤
      eLpNorm (fun x ↦ ((M ^ (n + 1) : ℝ) : ℂ) • hypergroupBorelEval f (a (n + 1)) x) p
        (discreteHypergroupHaarMeasure K) := by
    refine eLpNorm_mono continuous_of_discreteTopology.aestronglyMeasurable fun x ↦ ?_
    simp only [hypergroupWeightedStepFn, norm_mul, Complex.norm_real, smul_eq_mul]
    have hprod_nonneg : 0 ≤ ∏ k ∈ Finset.range (n + 1), hypergroupWeightEval w (a k) x :=
      Finset.prod_nonneg fun k _ ↦ hypergroupWeightEval_nonneg (fun t ↦ (hw_pos t).le) _ _
    have hprod_le : ∏ k ∈ Finset.range (n + 1), hypergroupWeightEval w (a k) x ≤ M ^ (n + 1) := by
      calc
        ∏ k ∈ Finset.range (n + 1), hypergroupWeightEval w (a k) x
          ≤ ∏ _k ∈ Finset.range (n + 1), M :=
            Finset.prod_le_prod₀ (fun k _ ↦ hypergroupWeightEval_nonneg (fun t ↦ (hw_pos t).le) _ _)
              (fun k _ ↦ hypergroupWeightEval_le hM _ _)
        _ = M ^ (n + 1) := by simp
    rw [Real.norm_of_nonneg hprod_nonneg, Real.norm_of_nonneg (pow_nonneg hM_pos _)]
    exact mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)
  exact lt_of_le_of_lt hle (htr.const_smul ((M ^ (n + 1) : ℝ) : ℂ)).eLpNorm_lt_top

/-- Bounded linear operator $\Lambda_{n+1} : L^p(K, \mu) \toL[\mathbb{C}] L^p(K, \mu)$ from
**Definition 3.8** (lines 480–484). -/
noncomputable def hypergroupWeightedStepCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (a : ℕ → K) (w : K → ℝ) (hw_pos : ∀ x : K, 0 < w x)
    (hw_bdd : ∃ M : ℝ, ∀ x : K, w x ≤ M) (n : ℕ) :
    Lp ℂ p (discreteHypergroupHaarMeasure K) →L[ℂ]
      Lp ℂ p (discreteHypergroupHaarMeasure K) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        (memLp_hypergroupWeightedStepFn hp a w hw_pos hw_bdd n (Lp.memLp f)).toLp
          (hypergroupWeightedStepFn a w n (⇑f))
      map_add' := fun f g ↦ by
        ext1
        refine (ae_weightedPointMeasure_iff discreteHypergroupHaarWeight_pos).mpr fun x ↦ ?_
        have hfg : (⇑(f + g) : K → ℂ) = ⇑f + ⇑g := by
          ext y
          exact (ae_weightedPointMeasure_iff discreteHypergroupHaarWeight_pos).mp
            (Lp.coeFn_add f g) y
        have h1 := (ae_weightedPointMeasure_iff discreteHypergroupHaarWeight_pos).mp
          (memLp_hypergroupWeightedStepFn hp a w hw_pos hw_bdd n (Lp.memLp (f + g))).coeFn_toLp x
        have h2 := (ae_weightedPointMeasure_iff discreteHypergroupHaarWeight_pos).mp
          (Lp.coeFn_add
            ((memLp_hypergroupWeightedStepFn hp a w hw_pos hw_bdd n (Lp.memLp f)).toLp _)
            ((memLp_hypergroupWeightedStepFn hp a w hw_pos hw_bdd n (Lp.memLp g)).toLp _)) x
        have h3 := (ae_weightedPointMeasure_iff discreteHypergroupHaarWeight_pos).mp
          (memLp_hypergroupWeightedStepFn hp a w hw_pos hw_bdd n (Lp.memLp f)).coeFn_toLp x
        have h4 := (ae_weightedPointMeasure_iff discreteHypergroupHaarWeight_pos).mp
          (memLp_hypergroupWeightedStepFn hp a w hw_pos hw_bdd n (Lp.memLp g)).coeFn_toLp x
        rw [h1, h2, Pi.add_apply, h3, h4, hfg]
        simp [hypergroupWeightedStepFn, hypergroupBorelEval_add, mul_add]
      map_smul' := fun c f ↦ by
        ext1
        refine (ae_weightedPointMeasure_iff discreteHypergroupHaarWeight_pos).mpr fun x ↦ ?_
        have hcf : (⇑(c • f) : K → ℂ) = c • ⇑f := by
          ext y
          exact (ae_weightedPointMeasure_iff discreteHypergroupHaarWeight_pos).mp
            (Lp.coeFn_smul c f) y
        have h1 := (ae_weightedPointMeasure_iff discreteHypergroupHaarWeight_pos).mp
          (memLp_hypergroupWeightedStepFn hp a w hw_pos hw_bdd n (Lp.memLp (c • f))).coeFn_toLp x
        have h2 := (ae_weightedPointMeasure_iff discreteHypergroupHaarWeight_pos).mp
          (Lp.coeFn_smul c
            ((memLp_hypergroupWeightedStepFn hp a w hw_pos hw_bdd n (Lp.memLp f)).toLp _)) x
        have h3 := (ae_weightedPointMeasure_iff discreteHypergroupHaarWeight_pos).mp
          (memLp_hypergroupWeightedStepFn hp a w hw_pos hw_bdd n (Lp.memLp f)).coeFn_toLp x
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, hcf]
        simp [hypergroupWeightedStepFn, hypergroupBorelEval_smul, mul_left_comm] }
    (Classical.choose hw_bdd ^ (n + 1) *
      (discreteHypergroupHaarWeight (Hypergroup.inv (a (n + 1))) /
        discreteHypergroupHaarWeight (a (n + 1))) ^ (1 / p.toReal))
    fun f ↦ by
      let M : ℝ := Classical.choose hw_bdd
      have hM : ∀ x : K, w x ≤ M := Classical.choose_spec hw_bdd
      have hM_pos : 0 ≤ M := (hw_pos (Hypergroup.idElem : K)).le.trans (hM _)
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_toLp, Lp.norm_def]
      have hle1 : eLpNorm (hypergroupWeightedStepFn a w n (⇑f)) p
          (discreteHypergroupHaarMeasure K) ≤
          eLpNorm (fun x ↦ ((M ^ (n + 1) : ℝ) : ℂ) *
            hypergroupBorelEval (⇑f) (a (n + 1)) x) p
            (discreteHypergroupHaarMeasure K) := by
        refine eLpNorm_mono continuous_of_discreteTopology.aestronglyMeasurable fun x ↦ ?_
        simp only [hypergroupWeightedStepFn, norm_mul, Complex.norm_real]
        have hprod_nonneg : 0 ≤ ∏ k ∈ Finset.range (n + 1), hypergroupWeightEval w (a k) x :=
          Finset.prod_nonneg fun k _ ↦
            hypergroupWeightEval_nonneg (fun t ↦ (hw_pos t).le) _ _
        have hprod_le :
            ∏ k ∈ Finset.range (n + 1), hypergroupWeightEval w (a k) x ≤ M ^ (n + 1) := by
          calc
            ∏ k ∈ Finset.range (n + 1), hypergroupWeightEval w (a k) x
              ≤ ∏ _k ∈ Finset.range (n + 1), M :=
                Finset.prod_le_prod₀
                  (fun k _ ↦ hypergroupWeightEval_nonneg (fun t ↦ (hw_pos t).le) _ _)
                  (fun k _ ↦ hypergroupWeightEval_le hM _ _)
            _ = M ^ (n + 1) := by simp
        rw [Real.norm_of_nonneg hprod_nonneg, Real.norm_of_nonneg (pow_nonneg hM_pos _)]
        exact mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)
      have hsmul : eLpNorm (fun x ↦ ((M ^ (n + 1) : ℝ) : ℂ) *
          hypergroupBorelEval (⇑f) (a (n + 1)) x) p
          (discreteHypergroupHaarMeasure K) =
          ENNReal.ofReal (M ^ (n + 1)) *
            eLpNorm (fun x ↦ hypergroupBorelEval (⇑f) (a (n + 1)) x) p
              (discreteHypergroupHaarMeasure K) := by
        have h := eLpNorm_const_smul (((M ^ (n + 1) : ℝ) : ℂ))
          (fun x ↦ hypergroupBorelEval (⇑f) (a (n + 1)) x)
          (p := p) (μ := discreteHypergroupHaarMeasure K)
        rwa [← ofReal_norm, Complex.norm_real,
          Real.norm_of_nonneg (pow_nonneg hM_pos _)] at h
      have hle2 := (memLp_hypergroupBorelEval hp (a (n + 1)) (Lp.memLp f)).2
      have hcomb : eLpNorm (hypergroupWeightedStepFn a w n (⇑f)) p
          (discreteHypergroupHaarMeasure K) ≤
          (ENNReal.ofReal (M ^ (n + 1)) *
            ENNReal.ofReal
              ((discreteHypergroupHaarWeight (Hypergroup.inv (a (n + 1))) /
                discreteHypergroupHaarWeight (a (n + 1))) ^ (1 / p.toReal))) *
            eLpNorm (⇑f) p (discreteHypergroupHaarMeasure K) := by
        calc
          eLpNorm (hypergroupWeightedStepFn a w n (⇑f)) p (discreteHypergroupHaarMeasure K)
            ≤ ENNReal.ofReal (M ^ (n + 1)) *
                eLpNorm (fun x ↦ hypergroupBorelEval (⇑f) (a (n + 1)) x) p
                  (discreteHypergroupHaarMeasure K) := hsmul ▸ hle1
          _ ≤ ENNReal.ofReal (M ^ (n + 1)) *
                (ENNReal.ofReal
                  ((discreteHypergroupHaarWeight (Hypergroup.inv (a (n + 1))) /
                    discreteHypergroupHaarWeight (a (n + 1))) ^ (1 / p.toReal)) *
                  eLpNorm (⇑f) p (discreteHypergroupHaarMeasure K)) := by
                gcongr
          _ = _ := by rw [mul_assoc]
      have htop : ((ENNReal.ofReal (M ^ (n + 1)) *
          ENNReal.ofReal
            ((discreteHypergroupHaarWeight (Hypergroup.inv (a (n + 1))) /
              discreteHypergroupHaarWeight (a (n + 1))) ^ (1 / p.toReal))) *
          eLpNorm (⇑f) p (discreteHypergroupHaarMeasure K)) ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
          (Lp.eLpNorm_ne_top f)
      have htoReal := ENNReal.toReal_mono htop hcomb
      have hC_nonneg : 0 ≤ (discreteHypergroupHaarWeight (Hypergroup.inv (a (n + 1))) /
          discreteHypergroupHaarWeight (a (n + 1))) ^ (1 / p.toReal) :=
        Real.rpow_nonneg
          (div_nonneg (discreteHypergroupHaarWeight_pos _).le
            (discreteHypergroupHaarWeight_pos _).le) _
      rwa [ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg hM_pos _),
        ENNReal.toReal_ofReal hC_nonneg] at htoReal

/-- **Definition 3.8** (lines 480–484): The sequence of bounded linear operators
$\Lambda_n : L^p(K, \mu) \toL[\mathbb{C}] L^p(K, \mu)$ on a discrete hypergroup $K$, where
$\Lambda_0 = \mathrm{id}$ and
$(\Lambda_{n+1} f)(x) = w(a_0 * x) w(a_1 * x) \cdots w(a_n * x) f(a_{n+1} * x)$. -/
@[expose] noncomputable def hypergroupWeightedOperatorSeq (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (a : ℕ → K) (w : K → ℝ) (hw_pos : ∀ x : K, 0 < w x)
    (hw_bdd : ∃ M : ℝ, ∀ x : K, w x ≤ M) :
    ℕ → Lp ℂ p (discreteHypergroupHaarMeasure K) →L[ℂ]
      Lp ℂ p (discreteHypergroupHaarMeasure K)
  | 0 => ContinuousLinearMap.id ℂ (Lp ℂ p (discreteHypergroupHaarMeasure K))
  | n + 1 => hypergroupWeightedStepCLM p hp a w hw_pos hw_bdd n

/-- At index $0$, `hypergroupWeightedOperatorSeq` is the identity operator on $L^p(K, \mu)$. -/
@[simp]
theorem hypergroupWeightedOperatorSeq_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (a : ℕ → K) (w : K → ℝ) (hw_pos : ∀ x : K, 0 < w x)
    (hw_bdd : ∃ M : ℝ, ∀ x : K, w x ≤ M) :
    hypergroupWeightedOperatorSeq p hp a w hw_pos hw_bdd 0 =
      ContinuousLinearMap.id ℂ (Lp ℂ p (discreteHypergroupHaarMeasure K)) :=
  rfl

/-- Pointwise formula for $\Lambda_{n+1} f$ at every $x \in K$ (Definition 3.8, line 482). -/
@[simp]
theorem hypergroupWeightedOperatorSeq_succ_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (a : ℕ → K) (w : K → ℝ) (hw_pos : ∀ x : K, 0 < w x)
    (hw_bdd : ∃ M : ℝ, ∀ x : K, w x ≤ M) (n : ℕ)
    (f : Lp ℂ p (discreteHypergroupHaarMeasure K)) (x : K) :
    (hypergroupWeightedOperatorSeq p hp a w hw_pos hw_bdd (n + 1) f) x =
      ((∏ k ∈ Finset.range (n + 1), hypergroupWeightEval w (a k) x : ℝ) : ℂ) *
        hypergroupBorelEval (⇑f) (a (n + 1)) x :=
  (ae_weightedPointMeasure_iff discreteHypergroupHaarWeight_pos).mp
    (memLp_hypergroupWeightedStepFn hp a w hw_pos hw_bdd n (Lp.memLp f)).coeFn_toLp x

end DiscreteHypergroupOperators

/-! ### Theorem 3.10 (lines 512–531) -/

section Theorem310

variable {K : Type*} [TopologicalSpace K] [T2Space K] [LocallyCompactSpace K]
  [DiscreteTopology K] [MeasurableSpace K] [BorelSpace K] [Hypergroup K]

/-- The test function $h_{a, w} : K \to \mathbb{C}$ from lines 512–513:
$h_{a, w} := \sum_{n \in \mathbb{N}_0} (w(a_0) w(a_1) \cdots w(a_n))^{-1} \chi_{\{a_{n+1}\}}$. -/
noncomputable def hypergroupInvProdWeight (a : ℕ → K) (w : K → ℝ) (x : K) : ℂ := by
  classical
  exact if h : ∃ n : ℕ, a (n + 1) = x then
    (((∏ k ∈ Finset.range (Classical.choose h + 1), w (a k) : ℝ) : ℂ))⁻¹
  else 0

/-- Evaluation of `hypergroupInvProdWeight a w` at $a_{n+1}$ for an injective sequence $a$. -/
@[simp]
theorem hypergroupInvProdWeight_apply_succ {X : Type*} {a : ℕ → X} (ha : Function.Injective a)
    (w : X → ℝ) (n : ℕ) :
    hypergroupInvProdWeight a w (a (n + 1)) =
      (((∏ k ∈ Finset.range (n + 1), w (a k) : ℝ) : ℂ))⁻¹ := by
  classical
  have hex : ∃ m : ℕ, a (m + 1) = a (n + 1) := ⟨n, rfl⟩
  simp only [hypergroupInvProdWeight, hex, ↓reduceDIte]
  have hchoose : Classical.choose hex = n :=
    Nat.succ.inj (ha (Classical.choose_spec hex))
  rw [hchoose]

/-- Internal combined non-$\sigma$-$\lambda$-porosity and non-$\sigma$-porosity form of
**Theorem 3.10** (lines 515–531). -/
private theorem not_isSigmaPorous_and_lambda_nonHypercyclicVectors_hypergroupWeightedOperatorSeq
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {a : ℕ → K} (ha : Function.Injective a) {w : K → ℝ}
    (hw_pos : ∀ x : K, 0 < w x) (hw_bdd : ∃ M : ℝ, ∀ x : K, w x ≤ M)
    (hh : MemLp (hypergroupInvProdWeight a w) p (discreteHypergroupHaarMeasure K)) :
    (∀ lam : ℝ, 0 < lam →
      ¬ IsSigmaLambdaPorous lam
        (nonHypercyclicVectors (hypergroupWeightedOperatorSeq p hp a w hw_pos hw_bdd))) ∧
      ¬ IsSigmaPorous
        (nonHypercyclicVectors (hypergroupWeightedOperatorSeq p hp a w hw_pos hw_bdd)) := by
  let h_lp : Lp ℂ p (discreteHypergroupHaarMeasure K) :=
    hh.toLp (hypergroupInvProdWeight a w)
  have hh_apply : ∀ x : K, h_lp x = hypergroupInvProdWeight a w x :=
    (ae_weightedPointMeasure_iff discreteHypergroupHaarWeight_pos).mp hh.coeFn_toLp
  have hpoint : ∀ (F : Lp ℂ p (discreteHypergroupHaarMeasure K)) (x : K), ‖F x‖ ≤ ‖F‖ := by
    intro F x
    have h := (ae_weightedPointMeasure_iff discreteHypergroupHaarWeight_pos).mp
      (hasPointwiseLpBound_weightedPointMeasure hp one_le_discreteHypergroupHaarWeight F) x
    rw [Set.indicator_univ] at h
    exact h
  have hsub : gammaSetLpUniv p (discreteHypergroupHaarMeasure K) h_lp ⊆
      nonHypercyclicVectors (hypergroupWeightedOperatorSeq p hp a w hw_pos hw_bdd) := by
    intro f hf
    have hf_ge : ∀ x : K, ‖hypergroupInvProdWeight a w x‖ ≤ ‖f x‖ := by
      intro x
      have hx := (ae_weightedPointMeasure_iff discreteHypergroupHaarWeight_pos).mp hf x
      rwa [hh_apply x] at hx
    let c : ℝ := min ((w (a 0))⁻¹) 1
    have hc_pos : 0 < c := lt_min (inv_pos.mpr (hw_pos (a 0))) zero_lt_one
    refine mem_nonHypercyclicVectors_of_norm_ge hc_pos fun n ↦ ?_
    cases n with
    | zero =>
      rw [hypergroupWeightedOperatorSeq_zero, ContinuousLinearMap.id_apply]
      have h1 : (w (a 0))⁻¹ ≤ ‖f (a 1)‖ := by
        have hge := hf_ge (a 1)
        rw [hypergroupInvProdWeight_apply_succ ha w 0, Finset.prod_range_one, norm_inv,
          Complex.norm_real, Real.norm_of_nonneg (hw_pos (a 0)).le] at hge
        exact hge
      exact (min_le_left _ _).trans (h1.trans (hpoint f (a 1)))
    | succ n =>
      have hprod_pos : 0 < ∏ k ∈ Finset.range (n + 1), w (a k) :=
        Finset.prod_pos fun k _ ↦ hw_pos (a k)
      have h1 : 1 ≤ ‖(hypergroupWeightedOperatorSeq p hp a w hw_pos hw_bdd (n + 1) f)
          Hypergroup.idElem‖ := by
        rw [hypergroupWeightedOperatorSeq_succ_apply, norm_mul, Complex.norm_real]
        simp only [hypergroupWeightEval_idElem_right, hypergroupBorelEval_idElem_right]
        rw [Real.norm_of_nonneg hprod_pos.le]
        have hge := hf_ge (a (n + 1))
        rw [hypergroupInvProdWeight_apply_succ ha w n, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hprod_pos.le] at hge
        have hmul := mul_le_mul_of_nonneg_left hge hprod_pos.le
        rwa [mul_inv_cancel₀ hprod_pos.ne'] at hmul
      exact (min_le_right _ _).trans (h1.trans (hpoint _ Hypergroup.idElem))
  exact ⟨fun lam hlam ↦ not_isSigmaLambdaPorous_of_subset hsub
      (not_isSigmaLambdaPorous_gammaSetLpUniv_discreteHypergroup hp h_lp hlam),
    not_isSigmaPorous_of_subset hsub
      (not_isSigmaPorous_gammaSetLpUniv_discreteHypergroup hp h_lp)⟩

/-- **Theorem 3.10** (lines 515–531): Let $1 \le p < \infty$ and let $K$ be a discrete hypergroup
endowed with the left Haar measure (3.1). Let $a = (a_n)_{n \in \mathbb{N}_0}$ be a sequence in
$K$ with distinct terms, and let $w : K \to (0, \infty)$ be a bounded weight on $K$ such that
$h_{a, w} \in L^p(K, \mu)$. Then the set of all non-hypercyclic vectors of the sequence
$(\Lambda_n)_{n \in \mathbb{N}_0}$ is not $\sigma$-$\lambda$-porous for any $\lambda > 0$. -/
theorem not_isSigmaLambdaPorous_nonHypercyclicVectors_hypergroupWeightedOperatorSeq
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {a : ℕ → K} (ha : Function.Injective a) {w : K → ℝ}
    (hw_pos : ∀ x : K, 0 < w x) (hw_bdd : ∃ M : ℝ, ∀ x : K, w x ≤ M)
    (hh : MemLp (hypergroupInvProdWeight a w) p (discreteHypergroupHaarMeasure K))
    {lam : ℝ} (hlam : 0 < lam) :
    ¬ IsSigmaLambdaPorous lam
      (nonHypercyclicVectors (hypergroupWeightedOperatorSeq p hp a w hw_pos hw_bdd)) :=
  (not_isSigmaPorous_and_lambda_nonHypercyclicVectors_hypergroupWeightedOperatorSeq
    p hp ha hw_pos hw_bdd hh).1 lam hlam

/-- **Theorem 3.10** (lines 515–531): Under the hypotheses of Theorem 3.10, the set of all
non-hypercyclic vectors of $(\Lambda_n)_{n \in \mathbb{N}_0}$ is not $\sigma$-porous in
$L^p(K, \mu)$. -/
theorem not_isSigmaPorous_nonHypercyclicVectors_hypergroupWeightedOperatorSeq
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {a : ℕ → K} (ha : Function.Injective a) {w : K → ℝ}
    (hw_pos : ∀ x : K, 0 < w x) (hw_bdd : ∃ M : ℝ, ∀ x : K, w x ≤ M)
    (hh : MemLp (hypergroupInvProdWeight a w) p (discreteHypergroupHaarMeasure K)) :
    ¬ IsSigmaPorous
      (nonHypercyclicVectors (hypergroupWeightedOperatorSeq p hp a w hw_pos hw_bdd)) :=
  (not_isSigmaPorous_and_lambda_nonHypercyclicVectors_hypergroupWeightedOperatorSeq
    p hp ha hw_pos hw_bdd hh).2

end Theorem310

/-! ### General Locally Compact Hypergroup Definition 3.8 (lines 480–484) -/

section LocallyCompactHypergroupOperators

/-- Submodule of compactly supported continuous functions $C_c(K, \mathbb{C}) \subseteq C(K,
\mathbb{C})$. -/
@[expose] def compactSupportContinuousSubmodule (K : Type*) [TopologicalSpace K] :
    Submodule ℂ C(K, ℂ) where
  carrier := {g : C(K, ℂ) | HasCompactSupport g}
  zero_mem' := HasCompactSupport.zero
  add_mem' hg₁ hg₂ := hg₁.add hg₂
  smul_mem' _ _ hg := hg.smul_left

variable {K : Type*} [TopologicalSpace K] [T2Space K] [LocallyCompactSpace K]
  [MeasurableSpace K] [BorelSpace K] [Hypergroup K]

/-- Left Haar measure predicate on a locally compact hypergroup `K` (`main.tex`, line 468):
`μ` is nonzero, finite on compact sets, and left convolution-invariant (`δ_x * μ = μ`) on all
nonnegative compactly supported continuous functions `f : C_c^+(K)`. -/
@[expose] def IsLeftHaarMeasureHypergroup (μ : Measure K) : Prop :=
  μ ≠ 0 ∧ IsFiniteMeasureOnCompacts μ ∧
    ∀ (x : K) (f : C(K, ℝ)), HasCompactSupport f → (∀ t : K, 0 ≤ f t) →
      ∫⁻ y, ENNReal.ofReal (hypergroupWeightEval f x y) ∂μ = ∫⁻ y, ENNReal.ofReal (f y) ∂μ

/-- Continuity of `x ↦ hypergroupBorelEval g a x` for a continuous map `g : C(K, ℂ)`. -/
theorem continuous_hypergroupBorelEval (g : C(K, ℂ)) (a : K) :
    Continuous (fun x : K ↦ hypergroupBorelEval g a x) :=
  (Hypergroup.continuous_integral_conv g).comp (continuous_const.prodMk continuous_id)

/-- Continuity of `x ↦ hypergroupWeightEval w a x` for a continuous weight `w : K → ℝ`. -/
theorem continuous_hypergroupWeightEval {w : K → ℝ} (hw : Continuous w) (a : K) :
    Continuous (fun x : K ↦ hypergroupWeightEval w a x) := by
  let wC : C(K, ℂ) := ⟨fun t ↦ (w t : ℂ), Complex.continuous_ofReal.comp hw⟩
  have hfun : (fun x : K ↦ hypergroupWeightEval w a x) =
      fun x : K ↦ (hypergroupBorelEval wC a x).re := by
    ext x
    have hre : hypergroupBorelEval wC a x = ((hypergroupWeightEval w a x : ℝ) : ℂ) :=
      integral_ofReal
    rw [hre, Complex.ofReal_re]
  rw [hfun]
  exact Complex.continuous_re.comp (continuous_hypergroupBorelEval wC a)

/-- Uniform upper bound `hypergroupWeightEval w x y ≤ M` when `w` is continuous and `w ≤ M`. -/
theorem hypergroupWeightEval_le_of_continuous {w : K → ℝ} (hw : Continuous w) {M : ℝ}
    (hM : ∀ t : K, w t ≤ M) (x y : K) :
    hypergroupWeightEval w x y ≤ M := by
  let wC : C(K, ℂ) := ⟨fun t ↦ (w t : ℂ), Complex.continuous_ofReal.comp hw⟩
  have hi : Integrable w (Hypergroup.conv x y : Measure K) := by
    simpa [wC] using Complex.reCLM.integrable_comp (Hypergroup.integrable_of_continuous wC x y)
  rw [hypergroupWeightEval_def]
  calc
    ∫ t, w t ∂(Hypergroup.conv x y : Measure K)
      ≤ ∫ _, M ∂(Hypergroup.conv x y : Measure K) :=
        integral_mono hi (integrable_const M) hM
    _ = M := by simp [Measure.real]

omit [LocallyCompactSpace K] [Hypergroup K] in
/-- Every compactly supported continuous function `g : C(K, ℂ)` belongs to `ℒp ℂ p μ` for any
measure `μ` that is finite on compact sets. -/
theorem memLp_of_hasCompactSupport_continuousMap {p : ℝ≥0∞} {μ : Measure K}
    [IsFiniteMeasureOnCompacts μ] (g : C(K, ℂ)) (hg : HasCompactSupport g) :
    MemLp g p μ := by
  have hK : IsCompact (tsupport g) := hg.isCompact
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn g.continuous.continuousOn
  have hle : ∀ x : K, ‖g x‖ ≤ ‖(tsupport g).indicator (fun _ ↦ ((max C 0 : ℝ) : ℂ)) x‖ := by
    intro x
    by_cases hx : x ∈ tsupport g
    · rw [Set.indicator_of_mem hx, Complex.norm_real, Real.norm_of_nonneg (le_max_right _ _)]
      exact (hC x hx).trans (le_max_left _ _)
    · have hxg : g x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [hxg]
  have hmem : MemLp ((tsupport g).indicator (fun _ ↦ ((max C 0 : ℝ) : ℂ))) p μ :=
    memLp_indicator_const p hK.isClosed.measurableSet.nullMeasurableSet _
      (Or.inr hK.measure_lt_top.ne)
  exact hmem.mono g.continuous.aestronglyMeasurable (Eventually.of_forall hle)

omit [LocallyCompactSpace K] [Hypergroup K] in
/-- Linear embedding of compactly supported continuous functions into `Lp ℂ p μ`. -/
noncomputable def compactSupportToLp (p : ℝ≥0∞) (μ : Measure K)
    [IsFiniteMeasureOnCompacts μ] :
    compactSupportContinuousSubmodule K →ₗ[ℂ] Lp ℂ p μ where
  toFun g := (memLp_of_hasCompactSupport_continuousMap g.1 g.2).toLp g.1
  map_add' g₁ g₂ := by
    ext1
    filter_upwards
      [(memLp_of_hasCompactSupport_continuousMap (g₁ + g₂).1 (g₁ + g₂).2).coeFn_toLp,
        Lp.coeFn_add ((memLp_of_hasCompactSupport_continuousMap g₁.1 g₁.2).toLp g₁.1)
          ((memLp_of_hasCompactSupport_continuousMap g₂.1 g₂.2).toLp g₂.1),
        (memLp_of_hasCompactSupport_continuousMap g₁.1 g₁.2).coeFn_toLp,
        (memLp_of_hasCompactSupport_continuousMap g₂.1 g₂.2).coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4]
    rfl
  map_smul' c g := by
    ext1
    filter_upwards
      [(memLp_of_hasCompactSupport_continuousMap (c • g).1 (c • g).2).coeFn_toLp,
        Lp.coeFn_smul c ((memLp_of_hasCompactSupport_continuousMap g.1 g.2).toLp g.1),
        (memLp_of_hasCompactSupport_continuousMap g.1 g.2).coeFn_toLp] with x h1 h2 h3
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3]
    rfl

omit [Hypergroup K] in
private lemma exists_continuousMap_hasCompactSupport_eLpNorm_sub_le {p : ℝ≥0∞}
    (μ : Measure K) [μ.Regular] (hp : p ≠ ⊤) {f : K → ℂ} (hf : MemLp f p μ)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : C(K, ℂ), HasCompactSupport g ∧ eLpNorm (f - ⇑g) p μ ≤ ε := by
  suffices H : ∃ g : C(K, ℂ), eLpNorm (f - ⇑g) p μ ≤ ε ∧ HasCompactSupport g by
    exact ⟨H.choose, H.choose_spec.2, H.choose_spec.1⟩
  have hmain : ∃ g : K → ℂ, eLpNorm (f - g) p μ ≤ ε ∧ Continuous g ∧ MemLp g p μ ∧
      HasCompactSupport g := by
    apply hf.induction_dense hp _ _ _ hε
    · intro c t ht htμ ε' hε'
      rcases exists_Lp_half ℂ μ p hε' with ⟨δ, δpos, hδ⟩
      obtain ⟨η, ηpos, hη⟩ :
          ∃ η : ℝ≥0, 0 < η ∧ ∀ s : Set K, μ s ≤ η → NullMeasurableSet s μ →
            eLpNorm (s.indicator fun _ ↦ c) p μ ≤ δ :=
        exists_eLpNorm_indicator_le hp c δpos.ne'
      have hη_pos' : (0 : ℝ≥0∞) < η := ENNReal.coe_pos.2 ηpos
      obtain ⟨s, st, s_compact, s_closed, μs⟩ :
          ∃ s, s ⊆ t ∧ IsCompact s ∧ IsClosed s ∧ μ (t \ s) < η :=
        ht.exists_isCompact_isClosed_sdiff_lt htμ.ne hη_pos'.ne'
      have hsμ : μ s < ∞ := (measure_mono st).trans_lt htμ
      have I1 : eLpNorm ((s.indicator fun _ ↦ c) - t.indicator fun _ ↦ c) p μ ≤ δ := by
        rw [← eLpNorm_neg, neg_sub, ← indicator_sdiff st]
        exact hη _ μs.le (ht.diff s_closed.measurableSet).nullMeasurableSet
      obtain ⟨V, sV, V_open, _hV_lt, hV⟩ :
          ∃ V : Set K, V ⊇ s ∧ IsOpen V ∧ μ V < ∞ ∧ μ (V \ s) < η :=
        s_closed.measurableSet.exists_isOpen_sdiff_lt hsμ.ne hη_pos'.ne'
      obtain ⟨k, _k_compact, sk⟩ : ∃ k : Set K, IsCompact k ∧ s ⊆ interior k :=
        exists_compact_superset s_compact
      obtain ⟨φ, hφ_eq, hφ_supp, hφ_sub, hφ_mem⟩ :=
        exists_continuousMap_one_of_isCompact_subset_isOpen s_compact
          (V_open.inter isOpen_interior) (subset_inter sV sk)
      let g : K → ℂ := fun x ↦ (φ x : ℂ) * c
      have hg_cont : Continuous g :=
        (Complex.continuous_ofReal.comp φ.continuous).mul continuous_const
      have hg_supp : HasCompactSupport g := by
        refine HasCompactSupport.of_support_subset_isCompact hφ_supp fun x hx ↦ ?_
        apply subset_tsupport
        intro hzero
        apply hx
        simp [g, hzero]
      let gC : C(K, ℂ) := ⟨g, hg_cont⟩
      have hg_mem : MemLp g p μ := memLp_of_hasCompactSupport_continuousMap gC hg_supp
      have hg_bd0 : ∀ x, ‖g x‖ ≤ ‖c‖ := fun x ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hφ_mem x).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hφ_mem x).2
      have hg_bd : ∀ x, ‖g x - s.indicator (fun _ ↦ c) x‖ ≤ ‖(V \ s).indicator (fun _ ↦ c) x‖ := by
        intro x
        by_cases hxV : x ∈ V
        · by_cases hxs : x ∈ s
          · simp [g, hφ_eq hxs, hxs]
          · have hxVs : x ∈ V \ s := ⟨hxV, hxs⟩
            simp only [Set.indicator_of_notMem hxs, sub_zero, Set.indicator_of_mem hxVs]
            exact hg_bd0 x
        · have hxnots : x ∉ s := fun h ↦ hxV (sV h)
          have hnot_supp : x ∉ tsupport φ := fun h ↦ hxV (hφ_sub h).1
          have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hnot_supp
          simp [g, hφ0, hxnots]
      have I2 : eLpNorm (g - s.indicator fun _ ↦ c) p μ ≤ δ := by
        refine (eLpNorm_mono (hg_cont.aestronglyMeasurable.sub
          (aestronglyMeasurable_const.indicator s_closed.measurableSet)) hg_bd).trans ?_
        exact hη _ hV.le (V_open.measurableSet.diff s_closed.measurableSet).nullMeasurableSet
      have I3 : eLpNorm (g - t.indicator fun _ ↦ c) p μ ≤ ε' := by
        have htri := hδ _ _ I2 I1
        refine htri.le.trans_eq' ?_
        congr 1
        ext x
        simp
      exact ⟨g, I3, hg_cont, hg_mem, hg_supp⟩
    · rintro f₁ f₂ ⟨hf₁_cont, hf₁_mem, hf₁_supp⟩ ⟨hf₂_cont, hf₂_mem, hf₂_supp⟩
      exact ⟨hf₁_cont.add hf₂_cont, hf₁_mem.add hf₂_mem, hf₁_supp.add hf₂_supp⟩
  rcases hmain with ⟨g, hg_le, hg_cont, _, hg_supp⟩
  exact ⟨⟨g, hg_cont⟩, hg_le, hg_supp⟩

omit [Hypergroup K] in
private lemma denseRange_compactSupportToLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (μ : Measure K) [μ.Regular] :
    DenseRange (compactSupportToLp p μ) := by
  rw [Metric.denseRange_iff]
  intro f r hr
  rcases exists_continuousMap_hasCompactSupport_eLpNorm_sub_le μ hp (Lp.memLp f)
    (ENNReal.ofReal_pos.mpr (half_pos hr)).ne' with ⟨g, hg_supp, hle⟩
  refine ⟨⟨g, hg_supp⟩, ?_⟩
  rw [dist_comm, dist_eq_norm, Lp.norm_def]
  have hnorm_eq : eLpNorm (⇑(compactSupportToLp p μ ⟨g, hg_supp⟩ - f)) p μ =
      eLpNorm (⇑f - ⇑g) p μ := by
    rw [← eLpNorm_neg]
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (compactSupportToLp p μ ⟨g, hg_supp⟩) f,
      (memLp_of_hasCompactSupport_continuousMap g hg_supp (p := p) (μ := μ)).coeFn_toLp] with
      x h1 h2
    simp only [Pi.neg_apply, Pi.sub_apply, compactSupportToLp, LinearMap.coe_mk,
      AddHom.coe_mk] at h1 ⊢
    rw [h1, h2]
    ring
  rw [hnorm_eq]
  have hle_lt : eLpNorm (⇑f - ⇑g) p μ < ENNReal.ofReal r :=
    hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (half_lt_self hr))
  exact ((ENNReal.toReal_lt_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_lt.le)
    ENNReal.ofReal_ne_top).mpr hle_lt).trans_eq (ENNReal.toReal_ofReal hr.le)

/-- For any compactly supported continuous function `g : C(K, ℂ)`, any `a : K`, and any regular
left Haar measure `μ` on a locally compact hypergroup `K` (`1 ≤ p < ∞`), the hypergroup-translated
function `x ↦ g(a * x)` belongs to `ℒp ℂ p μ` with `eLpNorm` bounded by `eLpNorm g p μ`. -/
theorem memLp_hypergroupBorelEval_of_hasCompactSupport {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {μ : Measure K} [μ.Regular] (hμ : IsLeftHaarMeasureHypergroup μ) (a : K)
    (g : C(K, ℂ)) (hg : HasCompactSupport g) :
    MemLp (fun x : K ↦ hypergroupBorelEval g a x) p μ ∧
      eLpNorm (fun x : K ↦ hypergroupBorelEval g a x) p μ ≤ eLpNorm g p μ := by
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le Fact.out)
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hp_ge1 : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  let φ : C(K, ℝ) :=
    ⟨fun t ↦ ‖g t‖ ^ p.toReal, g.continuous.norm.rpow_const fun _ ↦ Or.inr hp_pos.le⟩
  have hφ_nonneg : ∀ t : K, 0 ≤ φ t := fun t ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hφ_supp : HasCompactSupport φ := by
    refine HasCompactSupport.of_support_subset_isCompact hg.isCompact fun t ht ↦ ?_
    apply subset_tsupport
    intro hg0
    apply ht
    simp [φ, hg0, Real.zero_rpow hp_pos.ne']
  have hpt : ∀ x : K, ‖hypergroupBorelEval g a x‖ ^ p.toReal ≤ hypergroupWeightEval φ a x := by
    intro x
    let ν : Measure K := (Hypergroup.conv a x : Measure K)
    have hnorm : ‖hypergroupBorelEval g a x‖ ≤ ∫ t, ‖g t‖ ∂ν :=
      norm_integral_le_integral_norm _
    have hrpow : ‖hypergroupBorelEval g a x‖ ^ p.toReal ≤ (∫ t, ‖g t‖ ∂ν) ^ p.toReal :=
      Real.rpow_le_rpow (norm_nonneg _) hnorm hp_pos.le
    have hcont_on : ContinuousOn (fun r : ℝ ↦ r ^ p.toReal) (Set.Ici 0) :=
      continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp_pos.le
    have hfi : Integrable (fun t ↦ ‖g t‖) ν :=
      (Hypergroup.integrable_of_continuous g a x).norm
    have hgi : Integrable (fun t ↦ ‖g t‖ ^ p.toReal) ν := by
      let φC : C(K, ℂ) := ⟨fun t ↦ (φ t : ℂ), Complex.continuous_ofReal.comp φ.continuous⟩
      simpa [φC, φ] using
        Complex.reCLM.integrable_comp (Hypergroup.integrable_of_continuous φC a x)
    have hjensen : (∫ t, ‖g t‖ ∂ν) ^ p.toReal ≤ ∫ t, ‖g t‖ ^ p.toReal ∂ν :=
      (convexOn_rpow hp_ge1).map_integral_le hcont_on isClosed_Ici
        (Eventually.of_forall fun t ↦ norm_nonneg _) hfi hgi
    exact hrpow.trans hjensen
  have hlint : ∫⁻ x, ‖hypergroupBorelEval g a x‖ₑ ^ p.toReal ∂μ ≤
      ∫⁻ x, ‖g x‖ₑ ^ p.toReal ∂μ := by
    calc
      ∫⁻ x, ‖hypergroupBorelEval g a x‖ₑ ^ p.toReal ∂μ
        ≤ ∫⁻ x, ENNReal.ofReal (hypergroupWeightEval φ a x) ∂μ := by
          refine lintegral_mono fun x ↦ ?_
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
          exact ENNReal.ofReal_le_ofReal (hpt x)
      _ = ∫⁻ x, ENNReal.ofReal (φ x) ∂μ := hμ.2.2 a φ hφ_supp hφ_nonneg
      _ = ∫⁻ x, ‖g x‖ₑ ^ p.toReal ∂μ := by
          refine lintegral_congr fun x ↦ ?_
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
          rfl
  have heLp_le : eLpNorm (fun x : K ↦ hypergroupBorelEval g a x) p μ ≤ eLpNorm g p μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp
        (continuous_hypergroupBorelEval g a).aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp g.continuous.aestronglyMeasurable]
    exact ENNReal.rpow_le_rpow hlint (one_div_nonneg.mpr hp_pos.le)
  have hg_mem := memLp_of_hasCompactSupport_continuousMap g hg (p := p) (μ := μ)
  exact ⟨lt_of_le_of_lt heLp_le hg_mem.eLpNorm_lt_top, heLp_le⟩

/-- Linear translation map on `compactSupportContinuousSubmodule K` into `Lp ℂ p μ`. -/
noncomputable def compactSupportTranslateLinearMap {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {μ : Measure K} [μ.Regular] (hμ : IsLeftHaarMeasureHypergroup μ) (a : K) :
    compactSupportContinuousSubmodule K →ₗ[ℂ] Lp ℂ p μ where
  toFun g := (memLp_hypergroupBorelEval_of_hasCompactSupport hp hμ a g.1 g.2).1.toLp
    (fun x ↦ hypergroupBorelEval g.1 a x)
  map_add' g₁ g₂ := by
    ext1
    filter_upwards
      [(memLp_hypergroupBorelEval_of_hasCompactSupport hp hμ a (g₁ + g₂).1
          (g₁ + g₂).2).1.coeFn_toLp,
        Lp.coeFn_add
          ((memLp_hypergroupBorelEval_of_hasCompactSupport hp hμ a g₁.1 g₁.2).1.toLp _)
          ((memLp_hypergroupBorelEval_of_hasCompactSupport hp hμ a g₂.1 g₂.2).1.toLp _),
        (memLp_hypergroupBorelEval_of_hasCompactSupport hp hμ a g₁.1 g₁.2).1.coeFn_toLp,
        (memLp_hypergroupBorelEval_of_hasCompactSupport hp hμ a g₂.1 g₂.2).1.coeFn_toLp] with
      x h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4]
    change hypergroupBorelEval (g₁.1 + g₂.1) a x =
      hypergroupBorelEval g₁.1 a x + hypergroupBorelEval g₂.1 a x
    rw [hypergroupBorelEval_def, hypergroupBorelEval_def, hypergroupBorelEval_def]
    exact integral_add (Hypergroup.integrable_of_continuous g₁.1 a x)
      (Hypergroup.integrable_of_continuous g₂.1 a x)
  map_smul' c g := by
    ext1
    filter_upwards
      [(memLp_hypergroupBorelEval_of_hasCompactSupport hp hμ a (c • g).1
          (c • g).2).1.coeFn_toLp,
        Lp.coeFn_smul c
          ((memLp_hypergroupBorelEval_of_hasCompactSupport hp hμ a g.1 g.2).1.toLp _),
        (memLp_hypergroupBorelEval_of_hasCompactSupport hp hμ a g.1 g.2).1.coeFn_toLp] with
      x h1 h2 h3
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3]
    exact hypergroupBorelEval_smul c g.1 a x

private lemma norm_compactSupportTranslateLinearMap_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {μ : Measure K} [μ.Regular] (hμ : IsLeftHaarMeasureHypergroup μ) (a : K)
    (g : compactSupportContinuousSubmodule K) :
    ‖compactSupportTranslateLinearMap hp hμ a g‖ ≤ 1 * ‖compactSupportToLp p μ g‖ := by
  rw [one_mul]
  simp only [compactSupportTranslateLinearMap, compactSupportToLp, LinearMap.coe_mk,
    AddHom.coe_mk, Lp.norm_def]
  rw [eLpNorm_congr_ae (MemLp.coeFn_toLp _), eLpNorm_congr_ae (MemLp.coeFn_toLp _)]
  have hle := (memLp_hypergroupBorelEval_of_hasCompactSupport hp hμ a g.1 g.2).2
  have hg_mem := memLp_of_hasCompactSupport_continuousMap g.1 g.2 (p := p) (μ := μ)
  exact ENNReal.toReal_mono hg_mem.eLpNorm_lt_top.ne hle

/-- Left hypergroup translation operator $f \mapsto (x \mapsto f(a * x))$ on $L^p(K, \mu)$ for an
arbitrary locally compact hypergroup $K$ with regular left Haar measure $\mu$ ($1 \le p < \infty$),
constructed by continuous extension from $C_c(K, \mathbb{C})$. -/
noncomputable def lcHypergroupLeftTranslateLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (μ : Measure K) [μ.Regular] (hμ : IsLeftHaarMeasureHypergroup μ) (a : K) :
    Lp ℂ p μ →L[ℂ] Lp ℂ p μ :=
  (compactSupportTranslateLinearMap hp hμ a).extendOfNorm (compactSupportToLp p μ)

/-- Operator norm of `lcHypergroupLeftTranslateLp` is at most $1$. -/
theorem norm_lcHypergroupLeftTranslateLp_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (μ : Measure K) [μ.Regular] (hμ : IsLeftHaarMeasureHypergroup μ) (a : K) :
    ‖lcHypergroupLeftTranslateLp p hp μ hμ a‖ ≤ 1 :=
  LinearMap.opNorm_extendOfNorm_le (denseRange_compactSupportToLp hp μ) zero_le_one
    (norm_compactSupportTranslateLinearMap_le hp hμ a)

/-- Action of `lcHypergroupLeftTranslateLp` on compactly supported continuous representatives:
$(L_a g)(x) = g(a * x)$ for $\mu$-a.e. $x \in K$. -/
theorem lcHypergroupLeftTranslateLp_compactSupportToLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (μ : Measure K) [μ.Regular] (hμ : IsLeftHaarMeasureHypergroup μ) (a : K)
    (g : compactSupportContinuousSubmodule K) :
    lcHypergroupLeftTranslateLp p hp μ hμ a (compactSupportToLp p μ g) =ᵐ[μ]
      fun x : K ↦ hypergroupBorelEval g.1 a x := by
  have heq : lcHypergroupLeftTranslateLp p hp μ hμ a (compactSupportToLp p μ g) =
      compactSupportTranslateLinearMap hp hμ a g :=
    LinearMap.extendOfNorm_eq (denseRange_compactSupportToLp hp μ)
      ⟨1, norm_compactSupportTranslateLinearMap_le hp hμ a⟩ g
  rw [heq]
  exact (memLp_hypergroupBorelEval_of_hasCompactSupport hp hμ a g.1 g.2).1.coeFn_toLp

private theorem continuous_prod_hypergroupWeightEval (a : ℕ → K) {w : K → ℝ}
    (hw_cont : Continuous w) (n : ℕ) :
    Continuous (fun x : K ↦ ∏ k ∈ Finset.range (n + 1), hypergroupWeightEval w (a k) x) := by
  induction n with
  | zero =>
    simpa using continuous_hypergroupWeightEval hw_cont (a 0)
  | succ n ih =>
    have hfun : (fun x : K ↦ ∏ k ∈ Finset.range (n + 1 + 1), hypergroupWeightEval w (a k) x) =
        fun x : K ↦ (∏ k ∈ Finset.range (n + 1), hypergroupWeightEval w (a k) x) *
          hypergroupWeightEval w (a (n + 1)) x := by
      ext x
      exact Finset.prod_range_succ _ (n + 1)
    rw [hfun]
    exact ih.mul (continuous_hypergroupWeightEval hw_cont (a (n + 1)))

/-- Membership in `ℒp ℂ p μ` of the pointwise product of iterated convolution weights with `v`. -/
theorem memLp_lcHypergroupWeightProd_mul {p : ℝ≥0∞} {μ : Measure K}
    (a : ℕ → K) (w : K → ℝ) (hw_cont : Continuous w) (hw_pos : ∀ x : K, 0 < w x)
    (hw_bdd : ∃ M : ℝ, ∀ x : K, w x ≤ M) (n : ℕ) (v : Lp ℂ p μ) :
    MemLp (fun x : K ↦
      ((∏ k ∈ Finset.range (n + 1), hypergroupWeightEval w (a k) x : ℝ) : ℂ) * v x) p μ := by
  rcases hw_bdd with ⟨M, hM⟩
  have hM_pos : 0 ≤ M := (hw_pos (Hypergroup.idElem : K)).le.trans (hM _)
  have hcont : Continuous (fun x : K ↦
      ((∏ k ∈ Finset.range (n + 1), hypergroupWeightEval w (a k) x : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_prod_hypergroupWeightEval a hw_cont n)
  have haesm : AEStronglyMeasurable (fun x : K ↦
      ((∏ k ∈ Finset.range (n + 1), hypergroupWeightEval w (a k) x : ℝ) : ℂ) * v x) μ :=
    hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v)
  have hbd : ∀ x : K,
      ‖((∏ k ∈ Finset.range (n + 1), hypergroupWeightEval w (a k) x : ℝ) : ℂ) * v x‖ ≤
        ‖((M ^ (n + 1) : ℝ) : ℂ) * v x‖ := by
    intro x
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
    have hprod_nonneg : 0 ≤ ∏ k ∈ Finset.range (n + 1), hypergroupWeightEval w (a k) x :=
      Finset.prod_nonneg fun k _ ↦ hypergroupWeightEval_nonneg (fun t ↦ (hw_pos t).le) _ _
    have hprod_le : ∏ k ∈ Finset.range (n + 1), hypergroupWeightEval w (a k) x ≤ M ^ (n + 1) := by
      calc
        ∏ k ∈ Finset.range (n + 1), hypergroupWeightEval w (a k) x
          ≤ ∏ _k ∈ Finset.range (n + 1), M :=
            Finset.prod_le_prod₀
              (fun k _ ↦ hypergroupWeightEval_nonneg (fun t ↦ (hw_pos t).le) _ _)
              (fun k _ ↦ hypergroupWeightEval_le_of_continuous hw_cont hM _ _)
        _ = M ^ (n + 1) := by simp
    rw [Real.norm_of_nonneg hprod_nonneg, Real.norm_of_nonneg (pow_nonneg hM_pos _)]
    exact mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)
  exact ((Lp.memLp v).const_smul ((M ^ (n + 1) : ℝ) : ℂ)).mono haesm (Eventually.of_forall hbd)

/-- Multiplication operator on `Lp ℂ p μ` by the iterated convolution weight product
`x ↦ ∏ k ∈ Finset.range (n + 1), hypergroupWeightEval w (a k) x`. -/
noncomputable def lcHypergroupWeightMulCLM (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (μ : Measure K) (a : ℕ → K) (w : K → ℝ) (hw_cont : Continuous w)
    (hw_pos : ∀ x : K, 0 < w x) (hw_bdd : ∃ M : ℝ, ∀ x : K, w x ≤ M) (n : ℕ) :
    Lp ℂ p μ →L[ℂ] Lp ℂ p μ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦
        (memLp_lcHypergroupWeightProd_mul a w hw_cont hw_pos hw_bdd n v).toLp
          (fun x : K ↦
            ((∏ k ∈ Finset.range (n + 1), hypergroupWeightEval w (a k) x : ℝ) : ℂ) * v x)
      map_add' := fun u v ↦ by
        ext1
        filter_upwards
          [(memLp_lcHypergroupWeightProd_mul a w hw_cont hw_pos hw_bdd n (u + v)).coeFn_toLp,
            Lp.coeFn_add
              ((memLp_lcHypergroupWeightProd_mul a w hw_cont hw_pos hw_bdd n u).toLp _)
              ((memLp_lcHypergroupWeightProd_mul a w hw_cont hw_pos hw_bdd n v).toLp _),
            (memLp_lcHypergroupWeightProd_mul a w hw_cont hw_pos hw_bdd n u).coeFn_toLp,
            (memLp_lcHypergroupWeightProd_mul a w hw_cont hw_pos hw_bdd n v).coeFn_toLp,
            Lp.coeFn_add u v] with x h1 h2 h3 h4 huv
        rw [h1, h2, Pi.add_apply, h3, h4, huv, Pi.add_apply, mul_add]
      map_smul' := fun c v ↦ by
        ext1
        filter_upwards
          [(memLp_lcHypergroupWeightProd_mul a w hw_cont hw_pos hw_bdd n (c • v)).coeFn_toLp,
            Lp.coeFn_smul c
              ((memLp_lcHypergroupWeightProd_mul a w hw_cont hw_pos hw_bdd n v).toLp _),
            (memLp_lcHypergroupWeightProd_mul a w hw_cont hw_pos hw_bdd n v).coeFn_toLp,
            Lp.coeFn_smul c v] with x h1 h2 h3 hcv
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, hcv, Pi.smul_apply,
          smul_eq_mul, smul_eq_mul, mul_left_comm] }
    (Classical.choose hw_bdd ^ (n + 1))
    fun v ↦ by
      let M : ℝ := Classical.choose hw_bdd
      have hM : ∀ x : K, w x ≤ M := Classical.choose_spec hw_bdd
      have hM_pos : 0 ≤ M := (hw_pos (Hypergroup.idElem : K)).le.trans (hM _)
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_toLp, Lp.norm_def]
      have hcont : Continuous (fun x : K ↦
          ((∏ k ∈ Finset.range (n + 1), hypergroupWeightEval w (a k) x : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_prod_hypergroupWeightEval a hw_cont n)
      have haesm : AEStronglyMeasurable (fun x : K ↦
          ((∏ k ∈ Finset.range (n + 1), hypergroupWeightEval w (a k) x : ℝ) : ℂ) * v x) μ :=
        hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v)
      have hle : eLpNorm (fun x : K ↦
          ((∏ k ∈ Finset.range (n + 1), hypergroupWeightEval w (a k) x : ℝ) : ℂ) * v x) p μ ≤
          eLpNorm (fun x : K ↦ ((M ^ (n + 1) : ℝ) : ℂ) * v x) p μ := by
        refine eLpNorm_mono haesm fun x ↦ ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
        have hprod_nonneg : 0 ≤ ∏ k ∈ Finset.range (n + 1), hypergroupWeightEval w (a k) x :=
          Finset.prod_nonneg fun k _ ↦ hypergroupWeightEval_nonneg (fun t ↦ (hw_pos t).le) _ _
        have hprod_le :
            ∏ k ∈ Finset.range (n + 1), hypergroupWeightEval w (a k) x ≤ M ^ (n + 1) := by
          calc
            ∏ k ∈ Finset.range (n + 1), hypergroupWeightEval w (a k) x
              ≤ ∏ _k ∈ Finset.range (n + 1), M :=
                Finset.prod_le_prod₀
                  (fun k _ ↦ hypergroupWeightEval_nonneg (fun t ↦ (hw_pos t).le) _ _)
                  (fun k _ ↦ hypergroupWeightEval_le_of_continuous hw_cont hM _ _)
            _ = M ^ (n + 1) := by simp
        rw [Real.norm_of_nonneg hprod_nonneg, Real.norm_of_nonneg (pow_nonneg hM_pos _)]
        exact mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)
      have hsmul : eLpNorm (fun x : K ↦ ((M ^ (n + 1) : ℝ) : ℂ) * v x) p μ =
          ENNReal.ofReal (M ^ (n + 1)) * eLpNorm (⇑v) p μ := by
        have h := eLpNorm_const_smul (((M ^ (n + 1) : ℝ) : ℂ)) (⇑v) (p := p) (μ := μ)
        rwa [← ofReal_norm, Complex.norm_real,
          Real.norm_of_nonneg (pow_nonneg hM_pos _)] at h
      rw [hsmul] at hle
      have htop : ENNReal.ofReal (M ^ (n + 1)) * eLpNorm (⇑v) p μ ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top v)
      have htr := ENNReal.toReal_mono htop hle
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hM_pos _)] at htr

/-- Bounded linear operator $\Lambda_{n+1} : L^p(K, \mu) \toL[\mathbb{C}] L^p(K, \mu)$ from
**Definition 3.8** (lines 480–484) on an arbitrary locally compact hypergroup $K$ with regular left
Haar measure $\mu$. -/
noncomputable def lcHypergroupWeightedStepCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (μ : Measure K) [μ.Regular] (hμ : IsLeftHaarMeasureHypergroup μ) (a : ℕ → K) (w : K → ℝ)
    (hw_cont : Continuous w) (hw_pos : ∀ x : K, 0 < w x) (hw_bdd : ∃ M : ℝ, ∀ x : K, w x ≤ M)
    (n : ℕ) :
    Lp ℂ p μ →L[ℂ] Lp ℂ p μ :=
  (lcHypergroupWeightMulCLM p μ a w hw_cont hw_pos hw_bdd n).comp
    (lcHypergroupLeftTranslateLp p hp μ hμ (a (n + 1)))

/-- **Definition 3.8** (lines 480–484) on an arbitrary locally compact hypergroup $K$ with regular
left Haar measure $\mu$: the sequence of bounded linear operators
$\Lambda_n : L^p(K, \mu) \toL[\mathbb{C}] L^p(K, \mu)$ ($1 \le p < \infty$), where
$\Lambda_0 = \mathrm{id}$ and
$(\Lambda_{n+1} f)(x) = w(a_0 * x) \cdots w(a_n * x) f(a_{n+1} * x)$ on compactly supported
continuous functions (extended continuously to $L^p(K, \mu)$). -/
@[expose] noncomputable def lcHypergroupWeightedOperatorSeq (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (μ : Measure K) [μ.Regular] (hμ : IsLeftHaarMeasureHypergroup μ) (a : ℕ → K) (w : K → ℝ)
    (hw_cont : Continuous w) (hw_pos : ∀ x : K, 0 < w x) (hw_bdd : ∃ M : ℝ, ∀ x : K, w x ≤ M) :
    ℕ → Lp ℂ p μ →L[ℂ] Lp ℂ p μ
  | 0 => ContinuousLinearMap.id ℂ (Lp ℂ p μ)
  | n + 1 => lcHypergroupWeightedStepCLM p hp μ hμ a w hw_cont hw_pos hw_bdd n

/-- At index $0$, `lcHypergroupWeightedOperatorSeq` is the identity operator on $L^p(K, \mu)$. -/
@[simp]
theorem lcHypergroupWeightedOperatorSeq_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (μ : Measure K) [μ.Regular] (hμ : IsLeftHaarMeasureHypergroup μ) (a : ℕ → K) (w : K → ℝ)
    (hw_cont : Continuous w) (hw_pos : ∀ x : K, 0 < w x) (hw_bdd : ∃ M : ℝ, ∀ x : K, w x ≤ M) :
    lcHypergroupWeightedOperatorSeq p hp μ hμ a w hw_cont hw_pos hw_bdd 0 =
      ContinuousLinearMap.id ℂ (Lp ℂ p μ) :=
  rfl

/-- Almost-everywhere formula for `lcHypergroupWeightedOperatorSeq (n + 1)` on compactly supported
continuous functions $g \in C_c(K, \mathbb{C})$ (Definition 3.8, line 482). -/
theorem lcHypergroupWeightedOperatorSeq_succ_compactSupportToLp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (μ : Measure K) [μ.Regular] (hμ : IsLeftHaarMeasureHypergroup μ) (a : ℕ → K)
    (w : K → ℝ) (hw_cont : Continuous w) (hw_pos : ∀ x : K, 0 < w x)
    (hw_bdd : ∃ M : ℝ, ∀ x : K, w x ≤ M) (n : ℕ) (g : compactSupportContinuousSubmodule K) :
    lcHypergroupWeightedOperatorSeq p hp μ hμ a w hw_cont hw_pos hw_bdd (n + 1)
        (compactSupportToLp p μ g) =ᵐ[μ]
      fun x : K ↦
        ((∏ k ∈ Finset.range (n + 1), hypergroupWeightEval w (a k) x : ℝ) : ℂ) *
          hypergroupBorelEval g.1 (a (n + 1)) x := by
  let v := lcHypergroupLeftTranslateLp p hp μ hμ (a (n + 1)) (compactSupportToLp p μ g)
  have hv_ae := lcHypergroupLeftTranslateLp_compactSupportToLp p hp μ hμ (a (n + 1)) g
  filter_upwards
    [(memLp_lcHypergroupWeightProd_mul a w hw_cont hw_pos hw_bdd n v).coeFn_toLp, hv_ae] with
    x h1 h2
  change ((lcHypergroupWeightMulCLM p μ a w hw_cont hw_pos hw_bdd n v : Lp ℂ p μ) : K → ℂ) x = _
  dsimp only [lcHypergroupWeightMulCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk]
  rw [h1, h2]

end LocallyCompactHypergroupOperators

section LocallyCompactHypergroupWitness

open scoped Hypergroup in
/-- Unconditional non-vacuity witness for **Definition 3.8** on a non-discrete locally compact
hypergroup: Lebesgue measure `volume` on `ℝ` (equipped with `Hypergroup.instCommHypergroupReal`)
is a regular `IsLeftHaarMeasureHypergroup`, yielding `lcHypergroupWeightedOperatorSeq` on
`L^p(ℝ, volume)`. -/
private theorem isLeftHaarMeasureHypergroup_volume_real :
    IsLeftHaarMeasureHypergroup (volume : Measure ℝ) := by
  refine ⟨fun h ↦ ?_, inferInstance, fun x f _ _ ↦ ?_⟩
  · have h1 : (volume : Measure ℝ) (Set.Ioo (0 : ℝ) 1) = 1 := by simp
    rw [h] at h1
    simp at h1
  · have hfun : (fun y : ℝ ↦ ENNReal.ofReal (hypergroupWeightEval f x y)) =
        fun y : ℝ ↦ ENNReal.ofReal (f (x + y)) := by
      ext y
      simp [hypergroupWeightEval_def, Hypergroup.conv_lcaCommHypergroup, integral_dirac]
    rw [hfun]
    exact lintegral_add_left_eq_self (fun y : ℝ ↦ ENNReal.ofReal (f y)) x

open scoped Hypergroup in
example (a : ℕ → ℝ) :
    ∃ T : ℕ → Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ),
      T 0 = ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  ⟨lcHypergroupWeightedOperatorSeq 2 (by norm_num) (volume : Measure ℝ)
    isLeftHaarMeasureHypergroup_volume_real a (fun _ ↦ 1) continuous_const
    (fun _ ↦ zero_lt_one) ⟨1, fun _ ↦ le_rfl⟩, rfl⟩

end LocallyCompactHypergroupWitness

end Papers.arxiv_2301_02908
