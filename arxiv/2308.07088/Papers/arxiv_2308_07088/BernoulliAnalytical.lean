module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Hernandez, Angel Garcia-Fernandez,
   Simon Maskell, "Non-Myopic Sensor Control for Target Search and Track Using a Sample-Based
   GOSPA Implementation", arXiv:2308.07088, https://arxiv.org/abs/2308.07088. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07088.MultiStepGospa
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Analytical MS-GOSPA, Bayesian Posterior Recursion, and ELPF Clutter Likelihood

This module formalizes Sections 4.2–4.5 of Hernandez, Garcia-Fernandez, and Maskell
(`arXiv:2308.07088`):

1. **Bernoulli particle target-hypothesis mixture** (`Section 4.2`): discrete mixture measure
   `hypMeasure` over `Option ι` (`none ↦ ∅`, `some i ↦ {x i}`), integration formula
   `integral_hypMeasure`, and MS-GOSPA expansion `msGospa_hypMeasure`.
2. **Bayesian posterior weights** (`Section 4.3`): unnormalized posterior `unnormPost`,
   normalizers `gammaNorm` and `lambdaNorm`, full posterior `postProb`, target-conditional weights
   `targetPostWeight`, sequential Bayes recursion `postProb_snoc_eq_bayesStep`, and the repaired
   identity `lambdaNorm_div_gammaNorm_eq_one_sub_postProb_none`.
3. **Analytical MS-GOSPA decomposition** (`Section 4.4`): closed forms for `∅`
   (`msGospa_hypMeasure_empty`) and posterior mean singleton `{xHatE w x}`
   (`msGospa_hypMeasure_xHatE_sum`, `msGospa_hypMeasure_xHatE_coord`, and
   `msGospa_hypMeasure_xHatE_coord_two`), repaired truncated cross-covariance `crossCovCoord`,
   candidate-pair `mmsGospaOn_hypMeasure_pair`, and `mmsGospa_hypMeasure_eq_min_of_unique`.
4. **ELPF clutter likelihood proportionality** (`Section 4.5`): exact Poisson-clutter/Gaussian
   measurement likelihood `elpfExactLikelihood` and proportional likelihood `elpfPropLikelihood`,
   proving exact proportionality and equality of normalized posterior weights.
5. **Non-vacuity witness**: concrete two-particle witness on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

- `arXiv_manuscript_Oct_2023.tex` (`arXiv:2308.07088`):
  - Section 4.2 (eqs. `(445)-(460)`): `hypSet`, `bernoulliPrior`, `hypMeasure`,
    `isProbDist_bernoulliPrior`, `isProbabilityMeasure_hypMeasure`, `ae_card_le_one_hypMeasure`.
  - Section 4.3 (eqs. `(474)-(501)`, `(526)-(545)`): `msGospa_hypMeasure`, `unnormPost`,
    `gammaNorm`, `lambdaNorm`, `postProb`, `targetPostWeight`,
    `postProb_some_eq_mul_targetPostWeight`, `sum_postProb_some_eq_div`,
    `lambdaNorm_div_gammaNorm_eq_one_sub_postProb_none`, `postProb_snoc_eq_bayesStep`.
  - Section 4.4 (eqs. `(549)-(644)`): `inCutoff`, `msGospa_hypMeasure_empty`, `xHatE`,
    `truncWeight`, `truncTail`, `crossCovCoord`, `crossCovCoord_eq_sum_sq`,
    `crossCovCoord_eq_unweighted_of_forall_dist_le`, `msGospa_hypMeasure_xHatE_sum`,
    `msGospa_hypMeasure_xHatE_coord`, `msGospa_hypMeasure_xHatE_coord_two`,
    `mmsGospaOn_hypMeasure_pair`, `mmsGospa_hypMeasure_le_min`,
    `mmsGospa_hypMeasure_eq_min_of_unique`.
  - Section 4.5 (eqs. `(660)-(668)`): `elpfExactLikelihood`, `elpfPropLikelihood`,
    `elpfExactLikelihood_eq_const_mul_elpfPropLikelihood`,
    `targetPostWeight_elpfExact_eq_elpfProp`, `postProb_elpfExact_eq_elpfProp`.
-/

public section

open scoped BigOperators ENNReal NNReal Nat
open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace Papers.arxiv_2308_07088

section BernoulliMixture

/-- Target-hypothesis finite set map on `Option ι`: `none` represents no target (`∅`), and
`some i` represents a single target at state `x i` (`{x i}`). -/
def hypSet {α ι : Type*} (x : ι → α) : Option ι → Finset α
  | none => ∅
  | some i => {x i}

/-- Evaluation of `hypSet` at `none`. -/
@[simp, grind =]
lemma hypSet_none {α ι : Type*} (x : ι → α) : hypSet x none = ∅ := by rfl

/-- Evaluation of `hypSet` at `some i`. -/
@[simp, grind =]
lemma hypSet_some {α ι : Type*} (x : ι → α) (i : ι) : hypSet x (some i) = {x i} := by rfl

/-- Every target hypothesis set has cardinality at most `1`. -/
lemma hypSet_card_le_one {α ι : Type*} (x : ι → α) (o : Option ι) :
    (hypSet x o).card ≤ 1 := by
  cases o <;> simp

/-- Bernoulli prior probability mass over `Option ι` with target existence probability `r` and
single-target particle weights `w`. -/
noncomputable def bernoulliPrior {ι : Type*} (r : ℝ) (w : ι → ℝ) : Option ι → ℝ
  | none => 1 - r
  | some i => r * w i

/-- Unfolding formula for `bernoulliPrior`. -/
lemma bernoulliPrior_def {ι : Type*} (r : ℝ) (w : ι → ℝ) (o : Option ι) :
    bernoulliPrior r w o = Option.elim o (1 - r) (fun i ↦ r * w i) := by
  cases o <;> rfl

/-- Evaluation of `bernoulliPrior` at `none`. -/
@[simp, grind =]
lemma bernoulliPrior_none {ι : Type*} (r : ℝ) (w : ι → ℝ) :
    bernoulliPrior r w none = 1 - r := by rfl

/-- Evaluation of `bernoulliPrior` at `some i`. -/
@[simp, grind =]
lemma bernoulliPrior_some {ι : Type*} (r : ℝ) (w : ι → ℝ) (i : ι) :
    bernoulliPrior r w (some i) = r * w i := by rfl

/-- When `0 ≤ r ≤ 1` and `w` is a probability distribution on `ι`, `bernoulliPrior r w` is a
probability distribution on `Option ι`. -/
lemma isProbDist_bernoulliPrior {ι : Type*} [Fintype ι] {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {w : ι → ℝ} (hw : IsProbDist w) :
    IsProbDist (bernoulliPrior r w) := by
  rw [isProbDist_iff]
  refine ⟨?_, ?_⟩
  · rintro (_ | i)
    · simpa using sub_nonneg.mpr hr1
    · simpa using mul_nonneg hr0 (hw.nonneg i)
  · rw [Fintype.sum_option]
    simp only [bernoulliPrior_none, bernoulliPrior_some, ← Finset.mul_sum, hw.sum_eq_one]
    ring

/-- Finite-set mixture measure induced by weights `p : Option ι → ℝ` and particle locations `x`.
-/
noncomputable def hypMeasure {α ι : Type*} [MeasurableSpace (Finset α)]
    (p : Option ι → ℝ) (x : ι → α) : Measure (Finset α) :=
  Measure.sum fun o : Option ι ↦ ENNReal.ofReal (p o) • Measure.dirac (hypSet x o)

/-- Definitional unfolding of `hypMeasure`. -/
lemma hypMeasure_def {α ι : Type*} [MeasurableSpace (Finset α)]
    (p : Option ι → ℝ) (x : ι → α) :
    hypMeasure p x =
      Measure.sum fun o : Option ι ↦ ENNReal.ofReal (p o) • Measure.dirac (hypSet x o) := by
  rfl

/-- When `p` is a probability distribution on `Option ι`, `hypMeasure p x` is a probability
measure on `Finset α`. -/
lemma isProbabilityMeasure_hypMeasure {α ι : Type*} [MeasurableSpace (Finset α)] [Fintype ι]
    {p : Option ι → ℝ} (hp : IsProbDist p) (x : ι → α) :
    IsProbabilityMeasure (hypMeasure p x) := by
  refine ⟨?_⟩
  rw [hypMeasure_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  exact hp.sum_ofReal

/-- Every target-hypothesis mixture `hypMeasure p x` is supported on finite sets of cardinality at
most `1`. -/
lemma ae_card_le_one_hypMeasure {α ι : Type*} [MeasurableSpace (Finset α)]
    [MeasurableSingletonClass (Finset α)] [Countable ι] (p : Option ι → ℝ) (x : ι → α) :
    ∀ᵐ X ∂(hypMeasure p x), X.card ≤ 1 := by
  rw [hypMeasure_def, Measure.ae_sum_iff]
  intro o
  rw [ae_iff]
  simp [hypSet_card_le_one]

/-- Any real-valued function on `Finset α` is integrable against `hypMeasure p x`. -/
lemma integrable_hypMeasure {α ι : Type*} [MeasurableSpace (Finset α)]
    [MeasurableSingletonClass (Finset α)] [Finite ι] (p : Option ι → ℝ) (x : ι → α)
    (f : Finset α → ℝ) :
    Integrable f (hypMeasure p x) := by
  have : Fintype ι := Fintype.ofFinite ι
  rw [hypMeasure_def]
  exact integrable_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top) (hasSum_fintype _).summable

/-- Integration against `hypMeasure p x` expands as the weighted finite sum over `∅` and `{x i}`
(`Section 4.2`). -/
theorem integral_hypMeasure {α ι : Type*} [MeasurableSpace (Finset α)]
    [MeasurableSingletonClass (Finset α)] [Fintype ι] {p : Option ι → ℝ} (hp : IsProbDist p)
    (x : ι → α) (f : Finset α → ℝ) :
    ∫ X, f X ∂(hypMeasure p x) = p none * f ∅ + ∑ i, p (some i) * f {x i} := by
  rw [hypMeasure_def, integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top), tsum_fintype,
    Fintype.sum_option]
  simp only [smul_eq_mul, hypSet_none, hypSet_some, ENNReal.toReal_ofReal (hp.nonneg _)]

/-- MS-GOSPA error of estimate `Xhat` under target-hypothesis mixture `hypMeasure p x`
(`Section 4.3`, eq. `(474)`). -/
theorem msGospa_hypMeasure {α ι : Type*} [PseudoMetricSpace α] [MeasurableSpace (Finset α)]
    [MeasurableSingletonClass (Finset α)] [Fintype ι] (c : ℝ) {p : Option ι → ℝ}
    (hp : IsProbDist p) (x : ι → α) (Xhat : Finset α) :
    msGospa c (hypMeasure p x) Xhat =
      p none * Metric.gospaDist c 2 ∅ Xhat ^ 2 +
        ∑ i, p (some i) * Metric.gospaDist c 2 {x i} Xhat ^ 2 := by
  rw [msGospa_def]
  exact integral_hypMeasure hp x _

end BernoulliMixture

section BayesianPosterior

/-- Unnormalized Bayesian posterior weight of target hypothesis `o` given `t` measurement
likelihoods `lik` (`Section 4.3`, eqs. `(481)-(484)`). -/
noncomputable def unnormPost {ι : Type*} {t : ℕ} (r : ℝ) (w : ι → ℝ)
    (lik : Fin t → Option ι → ℝ) (o : Option ι) : ℝ :=
  bernoulliPrior r w o * ∏ j : Fin t, lik j o

/-- Unfolding formula for `unnormPost`. -/
lemma unnormPost_def {ι : Type*} {t : ℕ} (r : ℝ) (w : ι → ℝ)
    (lik : Fin t → Option ι → ℝ) (o : Option ι) :
    unnormPost r w lik o = bernoulliPrior r w o * ∏ j : Fin t, lik j o := by rfl

/-- Nonnegativity of `unnormPost` under valid Bernoulli prior and nonnegative likelihoods. -/
lemma unnormPost_nonneg {ι : Type*} {t : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {lik : Fin t → Option ι → ℝ}
    (hlik : ∀ j o, 0 ≤ lik j o) (o : Option ι) :
    0 ≤ unnormPost r w lik o := by
  rw [unnormPost_def]
  refine mul_nonneg ?_ (Finset.prod_nonneg fun j _ ↦ hlik j o)
  cases o with
  | none => simpa using sub_nonneg.mpr hr1
  | some i => simpa using mul_nonneg hr0 (hw i)

/-- One-step product unfolding for `unnormPost` over `Fin (t + 1)`. -/
lemma unnormPost_snoc {ι : Type*} {t : ℕ} (r : ℝ) (w : ι → ℝ)
    (lik : Fin (t + 1) → Option ι → ℝ) (o : Option ι) :
    unnormPost r w lik o = unnormPost r w (Fin.init lik) o * lik (Fin.last t) o := by
  rw [unnormPost_def, unnormPost_def, Fin.prod_univ_castSucc, mul_assoc]
  rfl

/-- Total posterior normalizing constant `γ_t` over all hypotheses `none` and `some i`
(`Section 4.3`, eq. `(501)`). -/
noncomputable def gammaNorm {ι : Type*} [Fintype ι] {t : ℕ} (r : ℝ) (w : ι → ℝ)
    (lik : Fin t → Option ι → ℝ) : ℝ :=
  ∑ o : Option ι, unnormPost r w lik o

/-- Definitional unfolding of `gammaNorm`. -/
lemma gammaNorm_def {ι : Type*} [Fintype ι] {t : ℕ} (r : ℝ) (w : ι → ℝ)
    (lik : Fin t → Option ι → ℝ) :
    gammaNorm r w lik = ∑ o : Option ι, unnormPost r w lik o := by rfl

/-- Target-existing posterior normalizing constant `λ_t` over `some i` (`Section 4.4`,
eq. `(534)`). -/
noncomputable def lambdaNorm {ι : Type*} [Fintype ι] {t : ℕ} (r : ℝ) (w : ι → ℝ)
    (lik : Fin t → Option ι → ℝ) : ℝ :=
  ∑ i : ι, unnormPost r w lik (some i)

/-- Definitional unfolding of `lambdaNorm`. -/
lemma lambdaNorm_def {ι : Type*} [Fintype ι] {t : ℕ} (r : ℝ) (w : ι → ℝ)
    (lik : Fin t → Option ι → ℝ) :
    lambdaNorm r w lik = ∑ i : ι, unnormPost r w lik (some i) := by rfl

/-- Splitting `gammaNorm` into the no-target hypothesis weight and `lambdaNorm`. -/
lemma gammaNorm_eq_add_lambdaNorm {ι : Type*} [Fintype ι] {t : ℕ} (r : ℝ) (w : ι → ℝ)
    (lik : Fin t → Option ι → ℝ) :
    gammaNorm r w lik = unnormPost r w lik none + lambdaNorm r w lik := by
  rw [gammaNorm_def, lambdaNorm_def, Fintype.sum_option]

/-- Normalized posterior probability `p(x_o | z_{1:t}, a_{1:t})` (`Section 4.3`, eq. `(483)`). -/
noncomputable def postProb {ι : Type*} [Fintype ι] {t : ℕ} (r : ℝ) (w : ι → ℝ)
    (lik : Fin t → Option ι → ℝ) (o : Option ι) : ℝ :=
  unnormPost r w lik o / gammaNorm r w lik

/-- Definitional unfolding of `postProb`. -/
lemma postProb_def {ι : Type*} [Fintype ι] {t : ℕ} (r : ℝ) (w : ι → ℝ)
    (lik : Fin t → Option ι → ℝ) (o : Option ι) :
    postProb r w lik o = unnormPost r w lik o / gammaNorm r w lik := by rfl

/-- Normalized target-conditional posterior weight `w_{1:t}^i` (`Section 4.4`, eq. `(529)`). -/
noncomputable def targetPostWeight {ι : Type*} [Fintype ι] {t : ℕ} (r : ℝ) (w : ι → ℝ)
    (lik : Fin t → Option ι → ℝ) (i : ι) : ℝ :=
  unnormPost r w lik (some i) / lambdaNorm r w lik

/-- Definitional unfolding of `targetPostWeight`. -/
lemma targetPostWeight_def {ι : Type*} [Fintype ι] {t : ℕ} (r : ℝ) (w : ι → ℝ)
    (lik : Fin t → Option ι → ℝ) (i : ι) :
    targetPostWeight r w lik i = unnormPost r w lik (some i) / lambdaNorm r w lik := by rfl

/-- `postProb r w lik` is a probability distribution on `Option ι` whenever `0 ≤ r ≤ 1`,
`w` is a probability distribution, likelihoods are nonnegative, and `0 < gammaNorm r w lik`. -/
lemma isProbDist_postProb {ι : Type*} [Fintype ι] {t : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {w : ι → ℝ} (hw : IsProbDist w) {lik : Fin t → Option ι → ℝ}
    (hlik : ∀ j o, 0 ≤ lik j o) (hγ : 0 < gammaNorm r w lik) :
    IsProbDist (postProb r w lik) := by
  rw [isProbDist_iff]
  refine ⟨fun o ↦ ?_, ?_⟩
  · rw [postProb_def]
    exact div_nonneg (unnormPost_nonneg hr0 hr1 hw.nonneg hlik o) hγ.le
  · simp only [postProb_def, ← Finset.sum_div, ← gammaNorm_def]
    exact div_self hγ.ne'

/-- `targetPostWeight r w lik` is a probability distribution on `ι` whenever `0 ≤ r`,
`w` is a probability distribution, target likelihoods are nonnegative, and
`0 < lambdaNorm r w lik`. -/
lemma isProbDist_targetPostWeight {ι : Type*} [Fintype ι] {t : ℕ} {r : ℝ} (hr0 : 0 ≤ r)
    {w : ι → ℝ} (hw : IsProbDist w) {lik : Fin t → Option ι → ℝ}
    (hlik : ∀ j i, 0 ≤ lik j (some i)) (hlam : 0 < lambdaNorm r w lik) :
    IsProbDist (targetPostWeight r w lik) := by
  rw [isProbDist_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [targetPostWeight_def]
    refine div_nonneg ?_ hlam.le
    rw [unnormPost_def, bernoulliPrior_some]
    exact mul_nonneg (mul_nonneg hr0 (hw.nonneg i)) (Finset.prod_nonneg fun j _ ↦ hlik j i)
  · simp only [targetPostWeight_def, ← Finset.sum_div, ← lambdaNorm_def]
    exact div_self hlam.ne'

/-- Relationship between full posterior probability `postProb` and target-conditional posterior
weight `targetPostWeight` (`Section 4.4`, eq. `(541)`). -/
lemma postProb_some_eq_mul_targetPostWeight {ι : Type*} [Fintype ι] {t : ℕ} (r : ℝ)
    (w : ι → ℝ) (lik : Fin t → Option ι → ℝ) (hlam : lambdaNorm r w lik ≠ 0) (i : ι) :
    postProb r w lik (some i) =
      lambdaNorm r w lik * targetPostWeight r w lik i / gammaNorm r w lik := by
  rw [postProb_def, targetPostWeight_def, mul_div_cancel₀ _ hlam]

/-- Summing target-existing posterior probabilities yields `λ_t / γ_t` (`Section 4.4`,
repaired line `545`). -/
lemma sum_postProb_some_eq_div {ι : Type*} [Fintype ι] {t : ℕ} (r : ℝ) (w : ι → ℝ)
    (lik : Fin t → Option ι → ℝ) :
    ∑ i : ι, postProb r w lik (some i) = lambdaNorm r w lik / gammaNorm r w lik := by
  simp only [postProb_def, ← Finset.sum_div, lambdaNorm_def]

/-- Repaired line `545`: `λ_t / γ_t` equals `1 - p(x_0 | z_{1:t}, a_{1:t})`, the posterior
probability that a target **is** present (contrary to the paper's prose stating "not present"). -/
theorem lambdaNorm_div_gammaNorm_eq_one_sub_postProb_none {ι : Type*} [Fintype ι] {t : ℕ}
    (r : ℝ) (w : ι → ℝ) (lik : Fin t → Option ι → ℝ) (hγ : gammaNorm r w lik ≠ 0) :
    lambdaNorm r w lik / gammaNorm r w lik = 1 - postProb r w lik none := by
  have hsum : postProb r w lik none + ∑ i : ι, postProb r w lik (some i) = 1 := by
    rw [← Fintype.sum_option]
    simp only [postProb_def, ← Finset.sum_div, ← gammaNorm_def]
    exact div_self hγ
  linarith [sum_postProb_some_eq_div r w lik]

/-- Coupling between `postProb r w lik (some i)` and `targetPostWeight r w lik i` via
`1 - postProb r w lik none`. -/
lemma postProb_some_eq_one_sub_none_mul_targetPostWeight {ι : Type*} [Fintype ι] {t : ℕ}
    (r : ℝ) (w : ι → ℝ) (lik : Fin t → Option ι → ℝ)
    (hγ : gammaNorm r w lik ≠ 0) (hlam : lambdaNorm r w lik ≠ 0) (i : ι) :
    postProb r w lik (some i) =
      (1 - postProb r w lik none) * targetPostWeight r w lik i := by
  rw [postProb_some_eq_mul_targetPostWeight r w lik hlam i, mul_div_right_comm,
    lambdaNorm_div_gammaNorm_eq_one_sub_postProb_none r w lik hγ]

/-- Sequential one-step Bayes update for `postProb`. -/
theorem postProb_snoc_eq_bayesStep {ι : Type*} [Fintype ι] {t : ℕ} (r : ℝ) (w : ι → ℝ)
    (lik : Fin (t + 1) → Option ι → ℝ) (hγ_init : gammaNorm r w (Fin.init lik) ≠ 0)
    (o : Option ι) :
    postProb r w lik o =
      (postProb r w (Fin.init lik) o * lik (Fin.last t) o) /
        ∑ k : Option ι, postProb r w (Fin.init lik) k * lik (Fin.last t) k := by
  rw [postProb_def, unnormPost_snoc]
  have hnum : postProb r w (Fin.init lik) o * lik (Fin.last t) o =
      (unnormPost r w (Fin.init lik) o * lik (Fin.last t) o) / gammaNorm r w (Fin.init lik) := by
    rw [postProb_def, div_mul_eq_mul_div]
  have hden : (∑ k : Option ι, postProb r w (Fin.init lik) k * lik (Fin.last t) k) =
      gammaNorm r w lik / gammaNorm r w (Fin.init lik) := by
    simp_rw [postProb_def, div_mul_eq_mul_div, ← Finset.sum_div, ← unnormPost_snoc,
      ← gammaNorm_def]
  rw [hnum, hden, div_div_div_cancel_right₀ hγ_init]

/-- Scaling each step likelihood by a nonzero constant `C j` leaves `postProb` unchanged. -/
lemma postProb_const_mul_lik {ι : Type*} [Fintype ι] {t : ℕ} (r : ℝ) (w : ι → ℝ)
    (lik₁ lik₂ : Fin t → Option ι → ℝ) (C : Fin t → ℝ) (hC : ∀ j, C j ≠ 0)
    (heq : ∀ j o, lik₁ j o = C j * lik₂ j o) :
    postProb r w lik₁ = postProb r w lik₂ := by
  ext o
  have hun : ∀ k : Option ι, unnormPost r w lik₁ k = (∏ j : Fin t, C j) * unnormPost r w lik₂ k :=
    fun k ↦ by
      simp only [unnormPost_def, heq, Finset.prod_mul_distrib]
      ring
  have hγ : gammaNorm r w lik₁ = (∏ j : Fin t, C j) * gammaNorm r w lik₂ := by
    simp only [gammaNorm_def, hun, ← Finset.mul_sum]
  have hprod : (∏ j : Fin t, C j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hC j
  rw [postProb_def, postProb_def, hun o, hγ, mul_div_mul_left _ _ hprod]

/-- Scaling each step likelihood by a nonzero constant `C j` leaves `targetPostWeight`
unchanged. -/
lemma targetPostWeight_const_mul_lik {ι : Type*} [Fintype ι] {t : ℕ} (r : ℝ) (w : ι → ℝ)
    (lik₁ lik₂ : Fin t → Option ι → ℝ) (C : Fin t → ℝ) (hC : ∀ j, C j ≠ 0)
    (heq : ∀ j o, lik₁ j o = C j * lik₂ j o) :
    targetPostWeight r w lik₁ = targetPostWeight r w lik₂ := by
  ext i
  have hun : ∀ k : Option ι, unnormPost r w lik₁ k = (∏ j : Fin t, C j) * unnormPost r w lik₂ k :=
    fun k ↦ by
      simp only [unnormPost_def, heq, Finset.prod_mul_distrib]
      ring
  have hlam : lambdaNorm r w lik₁ = (∏ j : Fin t, C j) * lambdaNorm r w lik₂ := by
    simp only [lambdaNorm_def, hun, ← Finset.mul_sum]
  have hprod : (∏ j : Fin t, C j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hC j
  rw [targetPostWeight_def, targetPostWeight_def, hun (some i), hlam, mul_div_mul_left _ _ hprod]

end BayesianPosterior

section AnalyticalMsGospa

/-- Cutoff indicator `i_d(x, y) = 1` if `dist x y ≤ c` and `0` otherwise (`Section 4.4`,
eq. `(572)`). -/
noncomputable def inCutoff {α : Type*} [PseudoMetricSpace α] (c : ℝ) (x y : α) : ℝ :=
  if dist x y ≤ c then 1 else 0

/-- Definitional unfolding of `inCutoff`. -/
lemma inCutoff_def {α : Type*} [PseudoMetricSpace α] (c : ℝ) (x y : α) :
    inCutoff c x y = if dist x y ≤ c then 1 else 0 := by rfl

/-- `inCutoff` equals `1` when `dist x y ≤ c`. -/
@[simp]
lemma inCutoff_of_le {α : Type*} [PseudoMetricSpace α] {c : ℝ} {x y : α}
    (h : dist x y ≤ c) : inCutoff c x y = 1 := by
  rw [inCutoff_def]
  exact ite_eq_left_iff.mpr fun h' ↦ False.elim (h' h)

/-- `inCutoff` equals `0` when `c < dist x y`. -/
@[simp]
lemma inCutoff_of_gt {α : Type*} [PseudoMetricSpace α] {c : ℝ} {x y : α}
    (h : c < dist x y) : inCutoff c x y = 0 := by
  rw [inCutoff_def]
  exact ite_eq_right_iff.mpr fun h' ↦ False.elim (not_le_of_gt h h')

/-- Closed-form MS-GOSPA error of the empty estimate `∅` (`Section 4.4`, eqs. `(576)-(580)`). -/
theorem msGospa_hypMeasure_empty {α ι : Type*} [PseudoMetricSpace α]
    [MeasurableSpace (Finset α)] [MeasurableSingletonClass (Finset α)] [Fintype ι]
    {c : ℝ} (hc : 0 < c) {p : Option ι → ℝ} (hp : IsProbDist p) (x : ι → α) :
    msGospa c (hypMeasure p x) ∅ = (c ^ 2 / 2) * (1 - p none) := by
  rw [msGospa_hypMeasure c hp x ∅, Metric.gospaDist_empty_empty]
  have hsq : ∀ i : ι, Metric.gospaDist c 2 {x i} ∅ ^ 2 = c ^ 2 / 2 := fun i ↦ by
    rw [Metric.gospaDist_two_singleton_empty hc, div_pow, Real.sq_sqrt (by norm_num)]
  have hsum : p none + ∑ i : ι, p (some i) = 1 := by
    rw [← Fintype.sum_option]
    exact hp.sum_eq_one
  have hsum' : ∑ i : ι, p (some i) = 1 - p none := by linarith
  simp only [hsq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
  rw [← Finset.sum_mul, hsum', mul_comm]

section EuclideanCoordinates

variable {ι : Type*} [Fintype ι] {d : ℕ}

/-- Weighted particle-mean target estimate `X̂_e = ∑ i, w i • x i` on `EuclideanSpace ℝ (Fin d)`
(`Section 4.4`, eq. `(521)`). -/
noncomputable def xHatE (w : ι → ℝ) (x : ι → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ i, w i • x i

/-- Definitional unfolding of `xHatE`. -/
lemma xHatE_def (w : ι → ℝ) (x : ι → EuclideanSpace ℝ (Fin d)) :
    xHatE w x = ∑ i, w i • x i := by rfl

/-- Coordinate evaluation of `xHatE w x`. -/
@[simp]
lemma xHatE_apply (w : ι → ℝ) (x : ι → EuclideanSpace ℝ (Fin d)) (l : Fin d) :
    xHatE w x l = ∑ i, w i * x i l := by
  rw [xHatE_def]
  change (EuclideanSpace.proj l : EuclideanSpace ℝ (Fin d) → ℝ) (∑ i, w i • x i) = _
  rw [map_sum]
  simp [map_smul, smul_eq_mul]

/-- Truncated particle weight `w_underline^i = w^i i_d(x_i, X̂_e)` (`Section 4.4`, eq. `(625)`).
-/
noncomputable def truncWeight (c : ℝ) (w : ι → ℝ) (x : ι → EuclideanSpace ℝ (Fin d))
    (i : ι) : ℝ :=
  w i * inCutoff c (x i) (xHatE w x)

/-- Definitional unfolding of `truncWeight`. -/
lemma truncWeight_def (c : ℝ) (w : ι → ℝ) (x : ι → EuclideanSpace ℝ (Fin d)) (i : ι) :
    truncWeight c w x i = w i * inCutoff c (x i) (xHatE w x) := by rfl

/-- Sum of weights of particles whose distance from `X̂_e` exceeds cutoff `c` (`Section 4.4`,
eq. `(631)`). -/
noncomputable def truncTail (c : ℝ) (w : ι → ℝ) (x : ι → EuclideanSpace ℝ (Fin d)) : ℝ :=
  1 - ∑ i, truncWeight c w x i

/-- Definitional unfolding of `truncTail`. -/
lemma truncTail_def (c : ℝ) (w : ι → ℝ) (x : ι → EuclideanSpace ℝ (Fin d)) :
    truncTail c w x = 1 - ∑ i, truncWeight c w x i := by rfl

/-- Repaired coordinate truncated cross-covariance `V̂_l(x)` (`Section 4.4`, eqs. `(620)-(622)`):
unlike the paper's unscaled middle term `(xHatE w x l)^2`, the middle term carries the
total truncated weight `∑ i, truncWeight c w x i` so that `crossCovCoord` matches
`∑ i, truncWeight c w x i * (x i l - xHatE w x l)^2`. -/
noncomputable def crossCovCoord (c : ℝ) (w : ι → ℝ) (x : ι → EuclideanSpace ℝ (Fin d))
    (l : Fin d) : ℝ :=
  (∑ i, truncWeight c w x i * x i l ^ 2) +
    (∑ i, truncWeight c w x i) * (xHatE w x l) ^ 2 -
    2 * (∑ i, truncWeight c w x i * x i l) * (xHatE w x l)

/-- Definitional unfolding of `crossCovCoord`. -/
lemma crossCovCoord_def (c : ℝ) (w : ι → ℝ) (x : ι → EuclideanSpace ℝ (Fin d)) (l : Fin d) :
    crossCovCoord c w x l =
      (∑ i, truncWeight c w x i * x i l ^ 2) +
        (∑ i, truncWeight c w x i) * (xHatE w x l) ^ 2 -
        2 * (∑ i, truncWeight c w x i * x i l) * (xHatE w x l) := by rfl

/-- Exact variance identity for `crossCovCoord`:
`crossCovCoord c w x l = ∑ i, truncWeight c w x i * (x i l - xHatE w x l) ^ 2`. -/
theorem crossCovCoord_eq_sum_sq (c : ℝ) (w : ι → ℝ) (x : ι → EuclideanSpace ℝ (Fin d))
    (l : Fin d) :
    crossCovCoord c w x l = ∑ i, truncWeight c w x i * (x i l - xHatE w x l) ^ 2 := by
  rw [crossCovCoord_def]
  have hexp : ∑ i, truncWeight c w x i * (x i l - xHatE w x l) ^ 2 =
      ∑ i, (truncWeight c w x i * x i l ^ 2 + truncWeight c w x i * xHatE w x l ^ 2 -
        2 * (truncWeight c w x i * x i l) * xHatE w x l) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- When all particles lie within cutoff `c` of `xHatE w x` and `w` sums to `1`,
`crossCovCoord` recovers the paper's un-weighted eq. `(620)` form. -/
theorem crossCovCoord_eq_paper_of_forall_dist_le {c : ℝ} (w : ι → ℝ)
    (hw : IsProbDist w) (x : ι → EuclideanSpace ℝ (Fin d))
    (hdist : ∀ i, dist (x i) (xHatE w x) ≤ c) (l : Fin d) :
    crossCovCoord c w x l =
      (∑ i, w i * x i l ^ 2) + (xHatE w x l) ^ 2 -
        2 * (∑ i, w i * x i l) * (xHatE w x l) := by
  rw [crossCovCoord_def]
  have htr : ∀ i, truncWeight c w x i = w i := fun i ↦ by
    rw [truncWeight_def, inCutoff_of_le (hdist i), mul_one]
  simp only [htr, hw.sum_eq_one, one_mul]

/-- When all particles lie within cutoff `c` of `xHatE w x` and `w` sums to `1`,
`crossCovCoord` reduces to the standard unweighted particle variance
`(∑ i, w i * x i l ^ 2) - (xHatE w x l) ^ 2`. -/
theorem crossCovCoord_eq_unweighted_of_forall_dist_le {c : ℝ} (w : ι → ℝ)
    (hw : IsProbDist w) (x : ι → EuclideanSpace ℝ (Fin d))
    (hdist : ∀ i, dist (x i) (xHatE w x) ≤ c) (l : Fin d) :
    crossCovCoord c w x l = (∑ i, w i * x i l ^ 2) - (xHatE w x l) ^ 2 := by
  rw [crossCovCoord_eq_paper_of_forall_dist_le w hw x hdist l, ← xHatE_apply w x l]
  ring

/-- MS-GOSPA error of an arbitrary singleton estimate `{y}` under `hypMeasure p x`
(`Section 4.4`, eqs. `(590)-(592)`). -/
theorem msGospa_hypMeasure_singleton {α : Type*} [PseudoMetricSpace α]
    [MeasurableSpace (Finset α)] [MeasurableSingletonClass (Finset α)]
    {c : ℝ} (hc : 0 < c) {p : Option ι → ℝ} (hp : IsProbDist p)
    (x : ι → α) (y : α) :
    msGospa c (hypMeasure p x) {y} =
      (c ^ 2 / 2) * p none +
        ∑ i, (inCutoff c (x i) y * dist (x i) y ^ 2 +
          (1 - inCutoff c (x i) y) * c ^ 2) * p (some i) := by
  rw [msGospa_hypMeasure c hp x {y}, Metric.gospaDist_two_empty_singleton hc, div_pow,
    Real.sq_sqrt (by norm_num)]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Metric.gospaDist_two_singleton_singleton_sq hc, inCutoff_def]
    ring

/-- MS-GOSPA error of singleton estimate `{xHatE w x}` expanded by particle (`Section 4.4`,
repaired eqs. `(590)-(592)`). -/
theorem msGospa_hypMeasure_xHatE_sum
    [MeasurableSpace (Finset (EuclideanSpace ℝ (Fin d)))]
    [MeasurableSingletonClass (Finset (EuclideanSpace ℝ (Fin d)))]
    {c : ℝ} (hc : 0 < c) {p : Option ι → ℝ} (hp : IsProbDist p)
    (w : ι → ℝ) (x : ι → EuclideanSpace ℝ (Fin d)) :
    msGospa c (hypMeasure p x) {xHatE w x} =
      (c ^ 2 / 2) * p none +
        ∑ i, (inCutoff c (x i) (xHatE w x) * dist (x i) (xHatE w x) ^ 2 +
          (1 - inCutoff c (x i) (xHatE w x)) * c ^ 2) * p (some i) :=
  msGospa_hypMeasure_singleton hc hp x (xHatE w x)

/-- Coordinate decomposition of MS-GOSPA for `{xHatE w x}` (`Section 4.4`, eqs. `(610)-(613)`).
-/
theorem msGospa_hypMeasure_xHatE_coord
    [MeasurableSpace (Finset (EuclideanSpace ℝ (Fin d)))]
    [MeasurableSingletonClass (Finset (EuclideanSpace ℝ (Fin d)))]
    {c : ℝ} (hc : 0 < c) {p : Option ι → ℝ} (hp : IsProbDist p)
    {w : ι → ℝ} (hw : IsProbDist w) (hpw : ∀ i, p (some i) = (1 - p none) * w i)
    (x : ι → EuclideanSpace ℝ (Fin d)) :
    msGospa c (hypMeasure p x) {xHatE w x} =
      (c ^ 2 / 2) * p none +
        (1 - p none) * ((∑ l : Fin d, crossCovCoord c w x l) + c ^ 2 * truncTail c w x) := by
  rw [msGospa_hypMeasure_xHatE_sum hc hp w x]
  congr 1
  have hdist : ∀ i, dist (x i) (xHatE w x) ^ 2 = ∑ l : Fin d, (x i l - xHatE w x l) ^ 2 :=
    fun i ↦ by
      rw [EuclideanSpace.dist_sq_eq]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Real.dist_eq, sq_abs]
  have hsum_cov :
      ∑ i, truncWeight c w x i * dist (x i) (xHatE w x) ^ 2 =
        ∑ l : Fin d, crossCovCoord c w x l := by
    simp_rw [hdist, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ (crossCovCoord_eq_sum_sq c w x l).symm
  have hsum_tail :
      ∑ i, (w i - truncWeight c w x i) * c ^ 2 = c ^ 2 * truncTail c w x := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, hw.sum_eq_one, truncTail_def, mul_comm]
  calc
    ∑ i, (inCutoff c (x i) (xHatE w x) * dist (x i) (xHatE w x) ^ 2 +
        (1 - inCutoff c (x i) (xHatE w x)) * c ^ 2) * p (some i)
      = ∑ i, (1 - p none) *
          (truncWeight c w x i * dist (x i) (xHatE w x) ^ 2 +
            (w i - truncWeight c w x i) * c ^ 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hpw i, truncWeight_def]
          ring
    _ = (1 - p none) *
          ((∑ i, truncWeight c w x i * dist (x i) (xHatE w x) ^ 2) +
            ∑ i, (w i - truncWeight c w x i) * c ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ = (1 - p none) * ((∑ l : Fin d, crossCovCoord c w x l) + c ^ 2 * truncTail c w x) := by
          rw [hsum_cov, hsum_tail]

/-- Planar (`d = 2`) coordinate decomposition of MS-GOSPA for `{xHatE w x}` (`Section 4.4`,
eqs. `(610)-(613)`). -/
theorem msGospa_hypMeasure_xHatE_coord_two
    (mS : MeasurableSpace (Finset (EuclideanSpace ℝ (Fin 2))))
    (hms : @MeasurableSingletonClass (Finset (EuclideanSpace ℝ (Fin 2))) mS)
    {c : ℝ} (hc : 0 < c) {p : Option ι → ℝ} (hp : IsProbDist p)
    {w : ι → ℝ} (hw : IsProbDist w) (hpw : ∀ i, p (some i) = (1 - p none) * w i)
    (x : ι → EuclideanSpace ℝ (Fin 2)) :
    @msGospa (EuclideanSpace ℝ (Fin 2)) _ mS c
        (@hypMeasure (EuclideanSpace ℝ (Fin 2)) ι mS p x) {xHatE w x} =
      (c ^ 2 / 2) * p none +
        (1 - p none) *
          (crossCovCoord c w x 0 + crossCovCoord c w x 1 + c ^ 2 * truncTail c w x) := by
  rw [@msGospa_hypMeasure_xHatE_coord ι _ 2 mS hms c hc p hp w hw hpw x, Fin.sum_univ_two]

end EuclideanCoordinates

section MmsOptimality

/-- Restricting `mmsGospaOn` to the candidate pair `{∅, {xHatE w x}}` yields the minimum of the
two analytical MS-GOSPA errors (`Section 4.4`, eqs. `(517)-(521)` and `(643)-(644)`). -/
theorem mmsGospaOn_hypMeasure_pair {ι : Type*} [Fintype ι] {d : ℕ}
    [MeasurableSpace (Finset (EuclideanSpace ℝ (Fin d)))]
    (c : ℝ) (p : Option ι → ℝ) (w : ι → ℝ) (x : ι → EuclideanSpace ℝ (Fin d)) :
    mmsGospaOn c (hypMeasure p x) ({∅, {xHatE w x}} : Set (Finset (EuclideanSpace ℝ (Fin d)))) =
      min (msGospa c (hypMeasure p x) ∅) (msGospa c (hypMeasure p x) {xHatE w x}) := by
  refine le_antisymm ?_ ?_
  · exact le_min
      (mmsGospaOn_le_msGospa c (hypMeasure p x) (by simp))
      (mmsGospaOn_le_msGospa c (hypMeasure p x) (by simp))
  · rw [mmsGospaOn_def]
    refine le_ciInf fun Xhat ↦ ?_
    rcases Set.mem_insert_iff.mp Xhat.2 with h0 | h1
    · rw [h0]
      exact min_le_left _ _
    · rw [Set.mem_singleton_iff.mp h1]
      exact min_le_right _ _

/-- Unconstrained `mmsGospa` is bounded above by the minimum over `{∅, {xHatE w x}}`. -/
theorem mmsGospa_hypMeasure_le_min {ι : Type*} [Fintype ι] {d : ℕ}
    [MeasurableSpace (Finset (EuclideanSpace ℝ (Fin d)))]
    (c : ℝ) (p : Option ι → ℝ) (w : ι → ℝ) (x : ι → EuclideanSpace ℝ (Fin d)) :
    mmsGospa c (hypMeasure p x) ≤
      min (msGospa c (hypMeasure p x) ∅) (msGospa c (hypMeasure p x) {xHatE w x}) :=
  le_min (mmsGospa_le_msGospa c (hypMeasure p x) ∅)
    (mmsGospa_le_msGospa c (hypMeasure p x) {xHatE w x})

/-- When all particle locations agree (`x i = x₀` for all `i`), unconstrained `mmsGospa` equals
the minimum of `msGospa` over `∅` and `{xHatE w x}`. -/
theorem mmsGospa_hypMeasure_eq_min_of_const {ι : Type*} [Fintype ι] {d : ℕ}
    [MeasurableSpace (Finset (EuclideanSpace ℝ (Fin d)))]
    [MeasurableSingletonClass (Finset (EuclideanSpace ℝ (Fin d)))]
    {c : ℝ} (hc : 0 < c) {p : Option ι → ℝ} (hp : IsProbDist p)
    {w : ι → ℝ} (hw : IsProbDist w) {x : ι → EuclideanSpace ℝ (Fin d)}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx : ∀ i, x i = x₀) :
    mmsGospa c (hypMeasure p x) =
      min (msGospa c (hypMeasure p x) ∅) (msGospa c (hypMeasure p x) {xHatE w x}) := by
  have hxHat : xHatE w x = x₀ := by
    ext l
    simp [xHatE_apply, hx, ← Finset.sum_mul, hw.sum_eq_one]
  rw [mmsGospa_eq_min_empty_singleton hc (ae_card_le_one_hypMeasure p x)
    (fun Xhat ↦ integrable_hypMeasure p x _)]
  congr 1
  refine le_antisymm ?_ ?_
  · exact ciInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact msGospa_nonneg _ _ _⟩ (xHatE w x)
  · refine le_ciInf fun y ↦ ?_
    rw [msGospa_hypMeasure c hp x {xHatE w x}, msGospa_hypMeasure c hp x {y}, hxHat]
    refine add_le_add ?_ (Finset.sum_le_sum fun i _ ↦ ?_)
    · rw [Metric.gospaDist_two_empty_singleton hc, Metric.gospaDist_two_empty_singleton hc]
    · rw [hx i, Metric.gospaDist_self hc (by norm_num)]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      exact mul_nonneg (hp.nonneg (some i)) (sq_nonneg _)

/-- Exact equality `mmsGospa = min (msGospa ... ∅) (msGospa ... {xHatE w x})` for a single
particle hypothesis (`[Unique ι]`). -/
theorem mmsGospa_hypMeasure_eq_min_of_unique {ι : Type*} [Unique ι] {d : ℕ}
    [MeasurableSpace (Finset (EuclideanSpace ℝ (Fin d)))]
    [MeasurableSingletonClass (Finset (EuclideanSpace ℝ (Fin d)))]
    {c : ℝ} (hc : 0 < c) {p : Option ι → ℝ} (hp : IsProbDist p)
    {w : ι → ℝ} (hw : IsProbDist w) (x : ι → EuclideanSpace ℝ (Fin d)) :
    mmsGospa c (hypMeasure p x) =
      min (msGospa c (hypMeasure p x) ∅) (msGospa c (hypMeasure p x) {xHatE w x}) :=
  mmsGospa_hypMeasure_eq_min_of_const hc hp hw (x₀ := x default) fun i ↦ by
    rw [Unique.eq_default i]

end MmsOptimality

end AnalyticalMsGospa

section ElpfClutterLikelihood

/-- Exact ELPF single-step measurement likelihood built from the Poisson false-alarm count
measure `(poissonMeasure (Real.toNNReal (lamFA * V))).real`, uniform spatial clutter density
`V⁻¹`, and multivariate Gaussian measurement density `multivariateGaussianPDFReal`
(`Section 4.5`). -/
noncomputable def elpfExactLikelihood {ι : Type*} {d : ℕ}
    (Pd lamFA V : ℝ) (fov : Set (EuclideanSpace ℝ (Fin d)))
    (S : Matrix (Fin d) (Fin d) ℝ) (x : ι → EuclideanSpace ℝ (Fin d)) :
    {N : ℕ} → (Fin N → EuclideanSpace ℝ (Fin d)) → Option ι → ℝ
  | 0, _, o =>
      let rFA : ℝ≥0 := Real.toNNReal (lamFA * V)
      let c0 := (poissonMeasure rFA).real {0} * V⁻¹ ^ 0
      match o with
      | none => c0
      | some i => by
          classical
          exact if x i ∈ fov then (1 - Pd) * c0 else c0
  | M + 1, Z, o =>
      let rFA : ℝ≥0 := Real.toNNReal (lamFA * V)
      let cMiss := (poissonMeasure rFA).real {M + 1} * V⁻¹ ^ (M + 1)
      let cHit := (poissonMeasure rFA).real {M} * V⁻¹ ^ M / ((M + 1 : ℕ) : ℝ)
      match o with
      | none => cMiss
      | some i => by
          classical
          exact if x i ∈ fov then
            (1 - Pd) * cMiss +
              Pd * cHit * ∑ k : Fin (M + 1), multivariateGaussianPDFReal (x i) S (Z k)
          else cMiss

/-- Proportional ELPF likelihood from Section 4.5, eqs. `(660)-(668)`. -/
noncomputable def elpfPropLikelihood {ι : Type*} {d : ℕ}
    (Pd lamFA : ℝ) (fov : Set (EuclideanSpace ℝ (Fin d)))
    (S : Matrix (Fin d) (Fin d) ℝ) (x : ι → EuclideanSpace ℝ (Fin d)) :
    {N : ℕ} → (Fin N → EuclideanSpace ℝ (Fin d)) → Option ι → ℝ
  | 0, _, o =>
      match o with
      | none => 1
      | some i => by
          classical
          exact if x i ∈ fov then 1 - Pd else 1
  | M + 1, Z, o =>
      match o with
      | none => lamFA
      | some i => by
          classical
          exact if x i ∈ fov then
            lamFA * (1 - Pd) +
              Pd * ∑ k : Fin (M + 1), multivariateGaussianPDFReal (x i) S (Z k)
          else lamFA

/-- Exact ELPF likelihood is a strictly positive constant multiple of `elpfPropLikelihood`
whenever `0 < V`, `0 ≤ lamFA`, and either `N = 0`, `N = 1`, or `0 < N ∧ 0 < lamFA`. -/
theorem elpfExactLikelihood_eq_const_mul_elpfPropLikelihood {ι : Type*} {d : ℕ}
    (Pd lamFA V : ℝ) (fov : Set (EuclideanSpace ℝ (Fin d)))
    (S : Matrix (Fin d) (Fin d) ℝ) (x : ι → EuclideanSpace ℝ (Fin d))
    {N : ℕ} (Z : Fin N → EuclideanSpace ℝ (Fin d))
    (hV : 0 < V) (hlam : 0 ≤ lamFA)
    (hN : N = 0 ∨ N = 1 ∨ (0 < N ∧ 0 < lamFA)) :
    ∃ C : ℝ, 0 < C ∧ ∀ o : Option ι,
      elpfExactLikelihood Pd lamFA V fov S x Z o =
        C * elpfPropLikelihood Pd lamFA fov S x Z o := by
  have hcoe : ((Real.toNNReal (lamFA * V) : ℝ≥0) : ℝ) = lamFA * V :=
    Real.coe_toNNReal (lamFA * V) (mul_nonneg hlam hV.le)
  cases N with
  | zero =>
      refine ⟨Real.exp (-(lamFA * V)), Real.exp_pos _, fun o ↦ ?_⟩
      have hc0 : (poissonMeasure (Real.toNNReal (lamFA * V))).real {0} * V⁻¹ ^ 0 =
          Real.exp (-(lamFA * V)) := by
        rw [poissonMeasure_real_singleton, hcoe]
        simp
      cases o with
      | none =>
          change (poissonMeasure (Real.toNNReal (lamFA * V))).real {0} * V⁻¹ ^ 0 =
            Real.exp (-(lamFA * V)) * 1
          rw [hc0, mul_one]
      | some i =>
          classical
          change (if x i ∈ fov then (1 - Pd) *
              ((poissonMeasure (Real.toNNReal (lamFA * V))).real {0} * V⁻¹ ^ 0)
            else (poissonMeasure (Real.toNNReal (lamFA * V))).real {0} * V⁻¹ ^ 0) =
            Real.exp (-(lamFA * V)) * (if x i ∈ fov then 1 - Pd else 1)
          rw [hc0]
          split_ifs <;> ring
  | succ M =>
      let C : ℝ := Real.exp (-(lamFA * V)) * lamFA ^ M / ((M + 1 : ℕ) ! : ℝ)
      have hC_pos : 0 < C := by
        have hfact : (0 : ℝ) < ((M + 1 : ℕ) ! : ℝ) := by exact_mod_cast Nat.factorial_pos (M + 1)
        rcases hN with h0 | h1 | ⟨_, hlam_pos⟩
        · omega
        · obtain rfl : M = 0 := by omega
          dsimp [C]
          positivity
        · dsimp [C]
          positivity
      have hmiss : (poissonMeasure (Real.toNNReal (lamFA * V))).real {M + 1} * V⁻¹ ^ (M + 1) =
          C * lamFA := by
        rw [poissonMeasure_real_singleton, hcoe, mul_pow, inv_pow]
        have hVpow : V ^ (M + 1) ≠ 0 := pow_ne_zero _ hV.ne'
        dsimp [C]
        calc
          Real.exp (-(lamFA * V)) * (lamFA ^ (M + 1) * V ^ (M + 1)) / ((M + 1) ! : ℝ) *
              (V ^ (M + 1))⁻¹
            = Real.exp (-(lamFA * V)) * lamFA ^ (M + 1) / ((M + 1) ! : ℝ) *
                (V ^ (M + 1) * (V ^ (M + 1))⁻¹) := by ring
          _ = Real.exp (-(lamFA * V)) * (lamFA ^ M * lamFA) / ((M + 1) ! : ℝ) * 1 := by
                rw [mul_inv_cancel₀ hVpow, pow_succ]
          _ = Real.exp (-(lamFA * V)) * lamFA ^ M / ((M + 1) ! : ℝ) * lamFA := by ring
      have hhit : (poissonMeasure (Real.toNNReal (lamFA * V))).real {M} * V⁻¹ ^ M /
          ((M + 1 : ℕ) : ℝ) = C := by
        rw [poissonMeasure_real_singleton, hcoe, mul_pow, inv_pow]
        have hVpow : V ^ M ≠ 0 := pow_ne_zero _ hV.ne'
        have hfact : ((M + 1 : ℕ) ! : ℝ) = ((M + 1 : ℕ) : ℝ) * (M ! : ℝ) := by
          exact_mod_cast Nat.factorial_succ M
        dsimp [C]
        calc
          Real.exp (-(lamFA * V)) * (lamFA ^ M * V ^ M) / (M ! : ℝ) * (V ^ M)⁻¹ /
              ((M + 1 : ℕ) : ℝ)
            = Real.exp (-(lamFA * V)) * lamFA ^ M / (((M + 1 : ℕ) : ℝ) * (M ! : ℝ)) *
                (V ^ M * (V ^ M)⁻¹) := by ring
          _ = Real.exp (-(lamFA * V)) * lamFA ^ M / ((M + 1) ! : ℝ) := by
                rw [mul_inv_cancel₀ hVpow, hfact, mul_one]
      refine ⟨C, hC_pos, fun o ↦ ?_⟩
      cases o with
      | none =>
          change (poissonMeasure (Real.toNNReal (lamFA * V))).real {M + 1} * V⁻¹ ^ (M + 1) =
            C * lamFA
          exact hmiss
      | some i =>
          classical
          change (if x i ∈ fov then
              (1 - Pd) *
                ((poissonMeasure (Real.toNNReal (lamFA * V))).real {M + 1} * V⁻¹ ^ (M + 1)) +
              Pd * ((poissonMeasure (Real.toNNReal (lamFA * V))).real {M} * V⁻¹ ^ M /
                ((M + 1 : ℕ) : ℝ)) *
                ∑ k : Fin (M + 1), multivariateGaussianPDFReal (x i) S (Z k)
            else (poissonMeasure (Real.toNNReal (lamFA * V))).real {M + 1} * V⁻¹ ^ (M + 1)) =
            C * (if x i ∈ fov then
              lamFA * (1 - Pd) +
                Pd * ∑ k : Fin (M + 1), multivariateGaussianPDFReal (x i) S (Z k)
            else lamFA)
          rw [hmiss, hhit]
          split_ifs <;> ring

/-- Normalized target-conditional posterior weights are identical under `elpfExactLikelihood` and
`elpfPropLikelihood` (`Section 4.5`). -/
theorem targetPostWeight_elpfExact_eq_elpfProp {ι : Type*} [Fintype ι] {t d : ℕ}
    (r : ℝ) (w : ι → ℝ) (Pd lamFA V : Fin t → ℝ)
    (fov : Fin t → Set (EuclideanSpace ℝ (Fin d)))
    (S : Fin t → Matrix (Fin d) (Fin d) ℝ) (x : ι → EuclideanSpace ℝ (Fin d))
    (N : Fin t → ℕ) (Z : (j : Fin t) → Fin (N j) → EuclideanSpace ℝ (Fin d))
    (hV : ∀ j, 0 < V j) (hlam : ∀ j, 0 ≤ lamFA j)
    (hN : ∀ j, N j = 0 ∨ N j = 1 ∨ (0 < N j ∧ 0 < lamFA j)) :
    targetPostWeight r w
        (fun j ↦ elpfExactLikelihood (Pd j) (lamFA j) (V j) (fov j) (S j) x (Z j)) =
      targetPostWeight r w
        (fun j ↦ elpfPropLikelihood (Pd j) (lamFA j) (fov j) (S j) x (Z j)) := by
  have hprop : ∀ j : Fin t, ∃ C : ℝ, 0 < C ∧ ∀ o : Option ι,
      elpfExactLikelihood (Pd j) (lamFA j) (V j) (fov j) (S j) x (Z j) o =
        C * elpfPropLikelihood (Pd j) (lamFA j) (fov j) (S j) x (Z j) o :=
    fun j ↦ elpfExactLikelihood_eq_const_mul_elpfPropLikelihood
      (Pd j) (lamFA j) (V j) (fov j) (S j) x (Z j) (hV j) (hlam j) (hN j)
  choose C hC_pos hC_eq using hprop
  exact targetPostWeight_const_mul_lik r w _ _ C (fun j ↦ (hC_pos j).ne') hC_eq

/-- Full normalized posterior distributions `postProb` are identical under `elpfExactLikelihood`
and `elpfPropLikelihood` (`Section 4.5`). -/
theorem postProb_elpfExact_eq_elpfProp {ι : Type*} [Fintype ι] {t d : ℕ}
    (r : ℝ) (w : ι → ℝ) (Pd lamFA V : Fin t → ℝ)
    (fov : Fin t → Set (EuclideanSpace ℝ (Fin d)))
    (S : Fin t → Matrix (Fin d) (Fin d) ℝ) (x : ι → EuclideanSpace ℝ (Fin d))
    (N : Fin t → ℕ) (Z : (j : Fin t) → Fin (N j) → EuclideanSpace ℝ (Fin d))
    (hV : ∀ j, 0 < V j) (hlam : ∀ j, 0 ≤ lamFA j)
    (hN : ∀ j, N j = 0 ∨ N j = 1 ∨ (0 < N j ∧ 0 < lamFA j)) :
    postProb r w
        (fun j ↦ elpfExactLikelihood (Pd j) (lamFA j) (V j) (fov j) (S j) x (Z j)) =
      postProb r w
        (fun j ↦ elpfPropLikelihood (Pd j) (lamFA j) (fov j) (S j) x (Z j)) := by
  have hprop : ∀ j : Fin t, ∃ C : ℝ, 0 < C ∧ ∀ o : Option ι,
      elpfExactLikelihood (Pd j) (lamFA j) (V j) (fov j) (S j) x (Z j) o =
        C * elpfPropLikelihood (Pd j) (lamFA j) (fov j) (S j) x (Z j) o :=
    fun j ↦ elpfExactLikelihood_eq_const_mul_elpfPropLikelihood
      (Pd j) (lamFA j) (V j) (fov j) (S j) x (Z j) (hV j) (hlam j) (hN j)
  choose C hC_pos hC_eq using hprop
  exact postProb_const_mul_lik r w _ _ C (fun j ↦ (hC_pos j).ne') hC_eq

end ElpfClutterLikelihood

section NonVacuityWitness

/-- Concrete planar (`EuclideanSpace ℝ (Fin 2)`) non-vacuity witness with two distinct nonzero
particles `x₀ = !₂[1, 1]`, `x₁ = !₂[11, 6]`, weights `[4/5, 1/5]`, existence probability
`r = 4/5`, and cutoff `c = 5`, explicitly exercising both `msGospa_hypMeasure_empty` and
`msGospa_hypMeasure_xHatE_coord_two` (with one in-cutoff particle and one out-of-cutoff particle).
-/
theorem bernoulliAnalytical_two_particle_witness
    (mS : MeasurableSpace (Finset (EuclideanSpace ℝ (Fin 2))))
    [hms : @MeasurableSingletonClass (Finset (EuclideanSpace ℝ (Fin 2))) mS] :
    let w : Fin 2 → ℝ := ![4 / 5, 1 / 5]
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 1], !₂[11, 6]]
    let p : Option (Fin 2) → ℝ := bernoulliPrior (4 / 5) w
    x 0 ≠ x 1 ∧ x 0 ≠ 0 ∧ x 1 ≠ 0 ∧
      xHatE w x = !₂[3, 2] ∧
      @msGospa _ _ mS 5 (@hypMeasure _ _ mS p x) ∅ = 10 ∧
      @msGospa _ _ mS 5 (@hypMeasure _ _ mS p x) {xHatE w x} = 97 / 10 := by
  let w : Fin 2 → ℝ := ![4 / 5, 1 / 5]
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 1], !₂[11, 6]]
  let p : Option (Fin 2) → ℝ := bernoulliPrior (4 / 5) w
  have hne01 : x 0 ≠ x 1 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [x] at h0
  have hx0 : x 0 ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [x] at h0
  have hx1 : x 1 ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [x] at h0
  have hxHat : xHatE w x = !₂[3, 2] := by
    ext l
    fin_cases l <;> norm_num [xHatE_apply, w, x, Fin.sum_univ_two]
  have hw : IsProbDist w := by
    rw [isProbDist_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [w]
    · norm_num [w, Fin.sum_univ_two]
  have hp : IsProbDist p := isProbDist_bernoulliPrior (by norm_num) (by norm_num) hw
  have hpw : ∀ i : Fin 2, p (some i) = (1 - p none) * w i := fun i ↦ by
    simp [p, bernoulliPrior_some, bernoulliPrior_none]
  have hd0 : dist (x 0) (xHatE w x) ≤ 5 := by
    rw [hxHat, ← sq_le_sq₀ dist_nonneg (by norm_num), EuclideanSpace.dist_sq_eq]
    simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]
    norm_num [x]
  have hd1 : 5 < dist (x 1) (xHatE w x) := by
    rw [hxHat, ← sq_lt_sq₀ (by norm_num) dist_nonneg, EuclideanSpace.dist_sq_eq]
    simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]
    norm_num [x]
  have htw0 : truncWeight 5 w x 0 = 4 / 5 := by
    rw [truncWeight_def, inCutoff_of_le hd0]
    norm_num [w]
  have htw1 : truncWeight 5 w x 1 = 0 := by
    rw [truncWeight_def, inCutoff_of_gt hd1]
    norm_num
  have htail : truncTail 5 w x = 1 / 5 := by
    rw [truncTail_def, Fin.sum_univ_two, htw0, htw1]
    norm_num
  have hcov0 : crossCovCoord 5 w x 0 = 16 / 5 := by
    rw [crossCovCoord_eq_sum_sq, Fin.sum_univ_two, htw0, htw1, hxHat]
    norm_num [x]
  have hcov1 : crossCovCoord 5 w x 1 = 4 / 5 := by
    rw [crossCovCoord_eq_sum_sq, Fin.sum_univ_two, htw0, htw1, hxHat]
    norm_num [x]
  have hempty : @msGospa _ _ mS 5 (@hypMeasure _ _ mS p x) ∅ = 10 := by
    rw [@msGospa_hypMeasure_empty (EuclideanSpace ℝ (Fin 2)) (Fin 2) _ mS hms _ 5 (by norm_num) p
      hp x]
    norm_num [p]
  have hmean : @msGospa _ _ mS 5 (@hypMeasure _ _ mS p x) {xHatE w x} = 97 / 10 := by
    rw [@msGospa_hypMeasure_xHatE_coord_two (Fin 2) _ mS hms 5 (by norm_num) p hp w hw hpw x,
      hcov0, hcov1, htail]
    norm_num [p]
  exact ⟨hne01, hx0, hx1, hxHat, hempty, hmean⟩

end NonVacuityWitness

end Papers.arxiv_2308_07088
