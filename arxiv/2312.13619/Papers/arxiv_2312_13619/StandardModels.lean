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

public import PaperLib.Statistics.Survival.CoxPartialLikelihood
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2312_13619.Basic
public import TauCeti.Probability.Distributions.Bernoulli.Basic
public import TauCeti.Probability.Distributions.VonMisesFisher.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Density
import all TauCeti.Probability.Distributions.VonMisesFisher.Basic

/-!
# Standard Statistical Models Yielding the Bradley–Terry Model

Formalization of Section 5 (§§5.1–5.5) of Ian Hamilton, Nicholas Tawn, and David Firth,
*The many routes to the ubiquitous Bradley-Terry model* (`arXiv:2312.13619v2`, 2025-08-07):
conditional and discriminal derivations from the Rasch model, Mallows' $\phi$-model on
standardized rankings, the von Mises–Fisher directional distribution, Cox proportional hazards
and stratified match partial likelihoods, and directed binary network models.

## Main declarations

- **§5.1 Rasch model**: `rasch_prob_one`, `rasch_joint_one_zero`, `rasch_sum_one_prob`,
  `rasch_sum_one_prob_pos`, `rasch_cond_eq_btLogProb`, `rasch_direct_difficulty`.
- **§5.2 Mallows' $\phi$-model**: `stdRankVec`, `stdRankOrderVec`, `sum_stdRankVec_eq_zero`,
  `norm_stdRankVec`, `stdRankVec_benchmark_example`, `mallowsDensity`,
  `mallowsDensity_sq_dist_mcCullaghVec`, `mallows_pair_ratio_eq_btLogProb`,
  `mcCullaghVec_ne_stdRankVec`.
- **§5.3 von Mises–Fisher distribution**: `mcCullaghSphereVec`, `vmfDensity`,
  `vmf_naturalMeasure_eq_withDensity`, `rnDeriv_vmf_naturalMeasure`,
  `vmf_exp_inner_mcCullaghSphereVec`, `vmf_density_ratio_mcCullaghSphereVec`,
  `vmf_pair_ratio_eq_btLogProb`, `uncountable_sphere_euclidean`,
  `finite_range_mcCullaghSphereVec`, `exists_sphere_ne_mcCullaghSphereVec`.
- **§5.4 Cox proportional hazards model**: `hasProportionalHazards_nullSingletonClass`,
  `map_survivalFun_eq_withDensity`, `cox_discriminal_btProb`,
  `cox_smooth_hazard_density_integral`, `cox_smooth_hazard_integral`,
  `cox_stratified_match_factor`, `cox_stratified_match_factor_btProb`.
- **§5.5 Network models**: `network_edge_prob_one`, `network_joint_one_zero`,
  `network_sum_one_prob`, `network_sum_one_prob_pos`, `network_cond_eq_btLogProb`,
  `latentSpaceDist`, `latentSpaceDist_symm`, `latentSpaceDist_triangle`,
  `network_latentSpace_cond_eq_btLogProb`.
-/

public section

namespace Papers.arxiv_2312_13619

open MeasureTheory ProbabilityTheory Filter Set
open scoped ProbabilityTheory ENNReal Topology InnerProductSpace

/-! ### Shared Bernoulli pair probability helpers (§5.1 and §5.5) -/

section BernoulliPairHelpers

private lemma sigmoid_eq_exp_div_one_add (x : ℝ) :
    Real.sigmoid x = Real.exp x / (1 + Real.exp x) := by
  rw [Real.sigmoid_def, Real.exp_neg]
  have hexp : Real.exp x ≠ 0 := Real.exp_ne_zero x
  have hden : 1 + Real.exp x ≠ 0 := by positivity
  field_simp; ring

private lemma one_sub_sigmoid_eq_div_one_add (x : ℝ) :
    1 - Real.sigmoid x = 1 / (1 + Real.exp x) := by
  rw [sigmoid_eq_exp_div_one_add]
  have hden : 1 + Real.exp x ≠ 0 := by positivity
  field_simp; ring

private lemma bernoulli_prob_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {p : unitInterval} (hX : HasLaw X Ber((1 : ℕ), 0, p) P) :
    P.real {ω | X ω = 1} = (p : ℝ) := by
  rw [hX.measureReal_eq (measurableSet_singleton (1 : ℕ))]
  exact bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton 1) rfl (by simp)

private lemma bernoulli_joint_one_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℕ} {p q : unitInterval} (hXY : IndepFun X Y P)
    (hX : HasLaw X Ber((1 : ℕ), 0, p) P) (hY : HasLaw Y Ber((1 : ℕ), 0, q) P) :
    P.real {ω | X ω = 1 ∧ Y ω = 0} = (p : ℝ) * (1 - (q : ℝ)) := by
  let _ : IsFiniteMeasure P := hX.isFiniteMeasure
  have hprod : HasLaw (fun ω ↦ (X ω, Y ω)) (Ber((1 : ℕ), 0, p).prod Ber((1 : ℕ), 0, q)) P :=
    hXY.hasLaw_prod hX hY
  have hpre : {ω | X ω = 1 ∧ Y ω = 0} =
      (fun ω ↦ (X ω, Y ω)) ⁻¹' (({(1 : ℕ)} : Set ℕ) ×ˢ {(0 : ℕ)}) := by ext ω; simp
  rw [hpre, ← map_measureReal_apply_of_aemeasurable hprod.aemeasurable
      ((measurableSet_singleton 1).prod (measurableSet_singleton 0)), hprod.map_eq,
    Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def,
    bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton 1) rfl (by simp),
    bernoulliMeasure_real_apply_of_notMem_of_mem q (measurableSet_singleton 0) (by simp) rfl]

private lemma bernoulli_sum_one_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℕ} {p q : unitInterval} (hXY : IndepFun X Y P)
    (hX : HasLaw X Ber((1 : ℕ), 0, p) P) (hY : HasLaw Y Ber((1 : ℕ), 0, q) P) :
    P.real {ω | X ω + Y ω = 1} = (p : ℝ) * (1 - (q : ℝ)) + (q : ℝ) * (1 - (p : ℝ)) := by
  let _ : IsFiniteMeasure P := hX.isFiniteMeasure
  have hprod : HasLaw (fun ω ↦ (X ω, Y ω)) (Ber((1 : ℕ), 0, p).prod Ber((1 : ℕ), 0, q)) P :=
    hXY.hasLaw_prod hX hY
  have hpre : {ω | X ω + Y ω = 1} =
      (fun ω ↦ (X ω, Y ω)) ⁻¹' {z : ℕ × ℕ | z.1 + z.2 = 1} := rfl
  have hset : {z : ℕ × ℕ | z.1 + z.2 = 1} =
      (({(1 : ℕ)} : Set ℕ) ×ˢ {(0 : ℕ)}) ∪ (({(0 : ℕ)} : Set ℕ) ×ˢ {(1 : ℕ)}) := by
    ext ⟨a, b⟩; simp only [mem_ofPred_eq, mem_union, mem_prod, mem_singleton_iff]; omega
  have hdisj : Disjoint (({(1 : ℕ)} : Set ℕ) ×ˢ {(0 : ℕ)}) (({(0 : ℕ)} : Set ℕ) ×ˢ {(1 : ℕ)}) := by
    rw [Set.disjoint_iff]; rintro ⟨a, b⟩ ⟨⟨ha1, _⟩, ⟨ha0, _⟩⟩; simp_all
  rw [hpre, ← map_measureReal_apply_of_aemeasurable hprod.aemeasurable .of_discrete,
    hprod.map_eq, hset,
    measureReal_union hdisj ((measurableSet_singleton 0).prod (measurableSet_singleton 1)),
    Measure.real_def, Measure.real_def, Measure.prod_prod, Measure.prod_prod,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def,
    ← Measure.real_def, ← Measure.real_def,
    bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton 1) rfl (by simp),
    bernoulliMeasure_real_apply_of_notMem_of_mem q (measurableSet_singleton 0) (by simp) rfl,
    bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton 0) (by simp) rfl,
    bernoulliMeasure_real_apply_of_mem_of_notMem q (measurableSet_singleton 1) rfl (by simp)]
  ring

private lemma logistic_bernoulli_joint_one_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℕ} {a b : ℝ} (hXY : IndepFun X Y P)
    (hX : HasLaw X Ber((1 : ℕ), 0, unitInterval.sigmoid a) P)
    (hY : HasLaw Y Ber((1 : ℕ), 0, unitInterval.sigmoid b) P) :
    P.real {ω | X ω = 1 ∧ Y ω = 0} = Real.exp a / ((1 + Real.exp a) * (1 + Real.exp b)) := by
  rw [bernoulli_joint_one_zero hXY hX hY]
  change Real.sigmoid a * (1 - Real.sigmoid b) = _
  rw [one_sub_sigmoid_eq_div_one_add, sigmoid_eq_exp_div_one_add, div_mul_div_comm, mul_one]

private lemma logistic_bernoulli_sum_one_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℕ} {a b : ℝ} (hXY : IndepFun X Y P)
    (hX : HasLaw X Ber((1 : ℕ), 0, unitInterval.sigmoid a) P)
    (hY : HasLaw Y Ber((1 : ℕ), 0, unitInterval.sigmoid b) P) :
    P.real {ω | X ω + Y ω = 1} =
      (Real.exp a + Real.exp b) / ((1 + Real.exp a) * (1 + Real.exp b)) := by
  rw [bernoulli_sum_one_prob hXY hX hY]
  change Real.sigmoid a * (1 - Real.sigmoid b) + Real.sigmoid b * (1 - Real.sigmoid a) = _
  simp_rw [one_sub_sigmoid_eq_div_one_add, sigmoid_eq_exp_div_one_add]
  have ha : 1 + Real.exp a ≠ 0 := by positivity
  have hb : 1 + Real.exp b ≠ 0 := by positivity
  field_simp

end BernoulliPairHelpers

/-! ### §5.1 Rasch model -/

section RaschModel

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Under the Rasch simple logistic model with ability `lam i` and item difficulty `δ`, the
passing probability is `exp (lam i - δ) / (1 + exp (lam i - δ))`. -/
theorem rasch_prob_one {X_i : Ω → ℕ} {lam : ι → ℝ} {δ : ℝ} {i : ι}
    (hXi : HasLaw X_i Ber((1 : ℕ), 0, unitInterval.sigmoid (lam i - δ)) P) :
    P.real {ω | X_i ω = 1} = Real.exp (lam i - δ) / (1 + Real.exp (lam i - δ)) := by
  rw [bernoulli_prob_one hXi]; exact sigmoid_eq_exp_div_one_add _

/-- Joint probability `P(X_i = 1, X_j = 0)` for independent Rasch test outcomes on the same test
of difficulty `δ`. -/
theorem rasch_joint_one_zero {X_i X_j : Ω → ℕ} {lam : ι → ℝ} {δ : ℝ} {i j : ι}
    (hindep : IndepFun X_i X_j P)
    (hXi : HasLaw X_i Ber((1 : ℕ), 0, unitInterval.sigmoid (lam i - δ)) P)
    (hXj : HasLaw X_j Ber((1 : ℕ), 0, unitInterval.sigmoid (lam j - δ)) P) :
    P.real {ω | X_i ω = 1 ∧ X_j ω = 0} =
      Real.exp (lam i - δ) / ((1 + Real.exp (lam i - δ)) * (1 + Real.exp (lam j - δ))) :=
  logistic_bernoulli_joint_one_zero hindep hXi hXj

/-- Probability `P(X_i + X_j = 1)` that exactly one of two candidates passes the test of
difficulty `δ`. -/
theorem rasch_sum_one_prob {X_i X_j : Ω → ℕ} {lam : ι → ℝ} {δ : ℝ} {i j : ι}
    (hindep : IndepFun X_i X_j P)
    (hXi : HasLaw X_i Ber((1 : ℕ), 0, unitInterval.sigmoid (lam i - δ)) P)
    (hXj : HasLaw X_j Ber((1 : ℕ), 0, unitInterval.sigmoid (lam j - δ)) P) :
    P.real {ω | X_i ω + X_j ω = 1} =
      (Real.exp (lam i - δ) + Real.exp (lam j - δ)) /
        ((1 + Real.exp (lam i - δ)) * (1 + Real.exp (lam j - δ))) :=
  logistic_bernoulli_sum_one_prob hindep hXi hXj

/-- In the Rasch model, the conditioning event `X_i + X_j = 1` has strictly positive
probability. -/
theorem rasch_sum_one_prob_pos {X_i X_j : Ω → ℕ} {lam : ι → ℝ} {δ : ℝ} {i j : ι}
    (hindep : IndepFun X_i X_j P)
    (hXi : HasLaw X_i Ber((1 : ℕ), 0, unitInterval.sigmoid (lam i - δ)) P)
    (hXj : HasLaw X_j Ber((1 : ℕ), 0, unitInterval.sigmoid (lam j - δ)) P) :
    0 < P.real {ω | X_i ω + X_j ω = 1} := by
  rw [rasch_sum_one_prob hindep hXi hXj]; positivity

/-- Conditional on `X_i + X_j = 1`, the probability that candidate `i` passed and `j` failed
equals `btLogProb lam i j = btProb (Real.exp ∘ lam) i j`, independent of test difficulty `δ`. -/
theorem rasch_cond_eq_btLogProb {X_i X_j : Ω → ℕ} {lam : ι → ℝ} {δ : ℝ} {i j : ι}
    (hindep : IndepFun X_i X_j P)
    (hXi : HasLaw X_i Ber((1 : ℕ), 0, unitInterval.sigmoid (lam i - δ)) P)
    (hXj : HasLaw X_j Ber((1 : ℕ), 0, unitInterval.sigmoid (lam j - δ)) P) :
    P.real {ω | X_i ω = 1 ∧ X_j ω = 0} / P.real {ω | X_i ω + X_j ω = 1} =
      btLogProb lam i j ∧
    P.real {ω | X_i ω = 1 ∧ X_j ω = 0} / P.real {ω | X_i ω + X_j ω = 1} =
      btProb (Real.exp ∘ lam) i j := by
  have hratio : P.real {ω | X_i ω = 1 ∧ X_j ω = 0} / P.real {ω | X_i ω + X_j ω = 1} =
      btLogProb lam i j := by
    rw [rasch_joint_one_zero hindep hXi hXj, rasch_sum_one_prob hindep hXi hXj, btLogProb_def,
      Real.exp_sub, Real.exp_sub]
    have h1 : 1 + Real.exp (lam i) / Real.exp δ ≠ 0 := by positivity
    have h2 : 1 + Real.exp (lam j) / Real.exp δ ≠ 0 := by positivity
    have h3 : Real.exp (lam i) / Real.exp δ + Real.exp (lam j) / Real.exp δ ≠ 0 := by positivity
    have h4 : Real.exp (lam i) + Real.exp (lam j) ≠ 0 := by positivity
    have hed : Real.exp δ ≠ 0 := Real.exp_ne_zero δ
    field_simp
  exact ⟨hratio, hratio.trans (btLogProb_eq_btProb_exp lam i j)⟩

/-- Direct Rasch substitution setting the test difficulty for `i` equal to comparator strength
`lam j` yields `btLogProb lam i j`. -/
theorem rasch_direct_difficulty (lam : ι → ℝ) (i j : ι) :
    Real.sigmoid (lam i - lam j) = btLogProb lam i j :=
  (btLogProb_eq_sigmoid lam i j).symm

end RaschModel

/-! ### §5.2 Mallows' φ-model -/

section MallowsModel

private lemma sum_range_add_one (n : ℕ) :
    ∑ k ∈ Finset.range n, ((k : ℝ) + 1) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_add_one_sq (n : ℕ) :
    ∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ 2 =
      (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Negated standardized rank vector in `EuclideanSpace ℝ (Fin n)` associated with permutation
`σ`, with `k`-th coordinate `((n + 1)/2 - (σ k + 1)) / √(n (n² - 1) / 12)`. -/
noncomputable def stdRankVec {n : ℕ} (σ : Equiv.Perm (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun k ↦
    (((n : ℝ) + 1) / 2 - ((σ k : ℕ) + 1 : ℝ)) / Real.sqrt ((n : ℝ) * ((n : ℝ) ^ 2 - 1) / 12)

/-- Definitional unfolding of `stdRankVec`. -/
theorem stdRankVec_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    stdRankVec σ = WithLp.toLp 2 fun k ↦
      (((n : ℝ) + 1) / 2 - ((σ k : ℕ) + 1 : ℝ)) /
        Real.sqrt ((n : ℝ) * ((n : ℝ) ^ 2 - 1) / 12) := by
  rfl

/-- Coordinatewise formula for `stdRankVec`. -/
@[simp, grind =]
theorem stdRankVec_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    stdRankVec σ k =
      (((n : ℝ) + 1) / 2 - ((σ k : ℕ) + 1 : ℝ)) /
        Real.sqrt ((n : ℝ) * ((n : ℝ) ^ 2 - 1) / 12) := by
  rfl

/-- McCullagh's original positive-sign standardized rank vector `-stdRankVec σ` with `k`-th
coordinate `((σ k + 1) - (n + 1)/2) / √(n (n² - 1) / 12)`. -/
noncomputable def stdRankOrderVec {n : ℕ} (σ : Equiv.Perm (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun k ↦
    (((σ k : ℕ) + 1 : ℝ) - ((n : ℝ) + 1) / 2) / Real.sqrt ((n : ℝ) * ((n : ℝ) ^ 2 - 1) / 12)

/-- Definitional unfolding of `stdRankOrderVec`. -/
theorem stdRankOrderVec_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    stdRankOrderVec σ = WithLp.toLp 2 fun k ↦
      (((σ k : ℕ) + 1 : ℝ) - ((n : ℝ) + 1) / 2) /
        Real.sqrt ((n : ℝ) * ((n : ℝ) ^ 2 - 1) / 12) := by
  rfl

/-- Coordinatewise formula for `stdRankOrderVec`. -/
@[simp, grind =]
theorem stdRankOrderVec_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    stdRankOrderVec σ k =
      (((σ k : ℕ) + 1 : ℝ) - ((n : ℝ) + 1) / 2) /
        Real.sqrt ((n : ℝ) * ((n : ℝ) ^ 2 - 1) / 12) := by
  rfl

/-- The signed rank vector `stdRankOrderVec σ` is the negation of `stdRankVec σ`. -/
theorem stdRankOrderVec_eq_neg_stdRankVec {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    stdRankOrderVec σ = -stdRankVec σ := by
  ext k; rw [stdRankOrderVec_apply, PiLp.neg_apply, stdRankVec_apply, ← neg_div, neg_sub]

/-- Standardized rank vectors have zero coordinate sum for every `n : ℕ`. -/
theorem sum_stdRankVec_eq_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∑ k : Fin n, stdRankVec σ k = 0 := by
  simp only [stdRankVec_apply, ← Finset.sum_div]
  have hcomp : ∑ k : Fin n, ((σ k : ℕ) + 1 : ℝ) = ∑ k : Fin n, ((k : ℕ) + 1 : ℝ) :=
    Equiv.sum_comp σ (fun k : Fin n ↦ ((k : ℕ) + 1 : ℝ))
  have hnum : ∑ k : Fin n, (((n : ℝ) + 1) / 2 - ((σ k : ℕ) + 1 : ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      hcomp, Fin.sum_univ_eq_sum_range (fun k ↦ ((k : ℝ) + 1)) n, sum_range_add_one]
    ring
  rw [hnum, zero_div]

/-- For `2 ≤ n`, every standardized rank vector lies on the unit sphere (`‖stdRankVec σ‖ = 1`). -/
theorem norm_stdRankVec {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    ‖stdRankVec σ‖ = 1 := by
  have hvar : 0 < (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 12 := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hcomp1 : ∑ k : Fin n, ((σ k : ℕ) + 1 : ℝ) = ∑ k : Fin n, ((k : ℕ) + 1 : ℝ) :=
    Equiv.sum_comp σ (fun k : Fin n ↦ ((k : ℕ) + 1 : ℝ))
  have hcomp2 : ∑ k : Fin n, ((σ k : ℕ) + 1 : ℝ) ^ 2 = ∑ k : Fin n, ((k : ℕ) + 1 : ℝ) ^ 2 :=
    Equiv.sum_comp σ (fun k : Fin n ↦ ((k : ℕ) + 1 : ℝ) ^ 2)
  have hsq : ‖stdRankVec σ‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs, stdRankVec_apply, div_pow, ← Finset.sum_div,
      Real.sq_sqrt hvar.le]
    have hnum : ∑ k : Fin n, (((n : ℝ) + 1) / 2 - ((σ k : ℕ) + 1 : ℝ)) ^ 2 =
        (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 12 := by
      have hexp : ∑ k : Fin n, (((n : ℝ) + 1) / 2 - ((σ k : ℕ) + 1 : ℝ)) ^ 2 =
          ∑ k : Fin n, ((((n : ℝ) + 1) / 2) ^ 2 - 2 * (((n : ℝ) + 1) / 2) * ((σ k : ℕ) + 1 : ℝ) +
            ((σ k : ℕ) + 1 : ℝ) ^ 2) := Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hcomp1, hcomp2,
        Fin.sum_univ_eq_sum_range (fun k ↦ ((k : ℝ) + 1)) n,
        Fin.sum_univ_eq_sum_range (fun k ↦ ((k : ℝ) + 1) ^ 2) n,
        sum_range_add_one, sum_range_add_one_sq]
      ring
    rw [hnum, div_self hvar.ne']
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]

/-- Benchmark example: the 1-indexed rank vector `(2, 3, 1, 4)` maps under `stdRankVec` to
`(1 / (2 * √5)) • (1, -1, 3, -3)`. -/
theorem stdRankVec_benchmark_example (σ : Equiv.Perm (Fin 4))
    (hσ : ∀ k : Fin 4, σ k = ![1, 2, 0, 3] k) :
    stdRankVec σ = (1 / (2 * Real.sqrt 5)) • WithLp.toLp 2 ![1, -1, 3, -3] := by
  ext k
  simp only [stdRankVec_apply, PiLp.smul_apply, smul_eq_mul, hσ k]
  fin_cases k <;> norm_num <;> ring

/-- Mallows' $\phi$-model density `K * exp (-phi * d x lam)` for proportionality constant `K`,
concentration `phi`, distance function `d`, observation `x`, and modal parameter `lam`. -/
noncomputable def mallowsDensity {ι : Type*} (K phi : ℝ)
    (d : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ) (x lam : EuclideanSpace ℝ ι) : ℝ :=
  K * Real.exp (-phi * d x lam)

/-- Definitional unfolding of `mallowsDensity`. -/
theorem mallowsDensity_def {ι : Type*} (K phi : ℝ)
    (d : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ) (x lam : EuclideanSpace ℝ ι) :
    mallowsDensity K phi d x lam = K * Real.exp (-phi * d x lam) := by
  rfl

/-- With squared Euclidean distance on unit vectors, Mallows' $\phi$-model evaluated at
McCullagh's pairwise outcome vector `mcCullaghVec i j` factors into a symmetric prefactor and
`exp ((√2 * phi) * (lam i - lam j))`. -/
theorem mallowsDensity_sq_dist_mcCullaghVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K phi : ℝ) {lam : EuclideanSpace ℝ ι} (hlam : ‖lam‖ = 1) {i j : ι} (hij : i ≠ j) :
    mallowsDensity K phi (fun a b ↦ ‖a - b‖ ^ 2) (mcCullaghVec i j) lam =
      K * Real.exp (-2 * phi) * Real.exp ((Real.sqrt 2 * phi) * (lam i - lam j)) := by
  have hdist : ‖mcCullaghVec i j - lam‖ ^ 2 = 2 - Real.sqrt 2 * (lam i - lam j) := by
    rw [norm_sub_sq_real, norm_mcCullaghVec hij, hlam, inner_mcCullaghVec_left]
    have hsqrt : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have h2 : 2 * (1 / Real.sqrt 2) = Real.sqrt 2 := by
      rw [mul_one_div, div_eq_iff hsqrt, Real.mul_self_sqrt two_pos.le]
    calc 1 ^ 2 - 2 * ((1 / Real.sqrt 2) * (lam i - lam j)) + 1 ^ 2
        = 2 - (2 * (1 / Real.sqrt 2)) * (lam i - lam j) := by ring
      _ = 2 - Real.sqrt 2 * (lam i - lam j) := by rw [h2]
  rw [mallowsDensity_def, hdist, mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- The pairwise normalized Mallows density over `{mcCullaghVec i j, mcCullaghVec j i}` equals
the Bradley–Terry log-strength probability `btLogProb (fun k ↦ (2 * √2 * phi) * lam k) i j`. -/
theorem mallows_pair_ratio_eq_btLogProb {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : ℝ} (hK : 0 < K) (phi : ℝ) {lam : EuclideanSpace ℝ ι} (hlam : ‖lam‖ = 1)
    {i j : ι} (hij : i ≠ j) :
    mallowsDensity K phi (fun a b ↦ ‖a - b‖ ^ 2) (mcCullaghVec i j) lam /
      (mallowsDensity K phi (fun a b ↦ ‖a - b‖ ^ 2) (mcCullaghVec i j) lam +
        mallowsDensity K phi (fun a b ↦ ‖a - b‖ ^ 2) (mcCullaghVec j i) lam) =
      btLogProb (fun k ↦ (2 * Real.sqrt 2 * phi) * lam k) i j := by
  rw [mallowsDensity_sq_dist_mcCullaghVec K phi hlam hij,
    mallowsDensity_sq_dist_mcCullaghVec K phi hlam hij.symm, btLogProb_def]
  have hpre : K * Real.exp (-2 * phi) ≠ 0 := mul_ne_zero hK.ne' (Real.exp_ne_zero _)
  have hsum : Real.exp ((Real.sqrt 2 * phi) * (lam i - lam j)) +
      Real.exp ((Real.sqrt 2 * phi) * (lam j - lam i)) ≠ 0 := by positivity
  have hden : Real.exp ((2 * Real.sqrt 2 * phi) * lam i) +
      Real.exp ((2 * Real.sqrt 2 * phi) * lam j) ≠ 0 := by positivity
  rw [← mul_add, mul_div_mul_left _ _ hpre, div_eq_div_iff hsum hden]
  have hswap : Real.exp ((Real.sqrt 2 * phi) * (lam i - lam j)) *
      Real.exp ((2 * Real.sqrt 2 * phi) * lam j) =
      Real.exp ((Real.sqrt 2 * phi) * (lam j - lam i)) *
        Real.exp ((2 * Real.sqrt 2 * phi) * lam i) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [mul_add, mul_add, hswap]; ring

/-- Sample-space separation for `4 ≤ n`: no pairwise McCullagh vector `mcCullaghVec i j`
(`i ≠ j`) equals a standardized permutation vector `stdRankVec σ`, since `mcCullaghVec i j` has
at least `n - 2 ≥ 2` zero coordinates while `stdRankVec σ` has at most one. -/
theorem mcCullaghVec_ne_stdRankVec {n : ℕ} (hn : 4 ≤ n) {i j : Fin n} (hij : i ≠ j)
    (σ : Equiv.Perm (Fin n)) :
    mcCullaghVec i j ≠ stdRankVec σ := by
  intro heq
  have hcard : ({i, j}ᶜ : Finset (Fin n)).card ≥ 2 := by
    rw [Finset.card_compl, Finset.card_pair hij, Fintype.card_fin]; omega
  obtain ⟨a, ha, b, hb, hab⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < ({i, j}ᶜ : Finset (Fin n)).card)
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at ha hb
  have hzero : ∀ k : Fin n, stdRankVec σ k = 0 → 2 * ((σ k : ℕ) + 1) = n + 1 := by
    intro k hk
    have hvar : 0 < Real.sqrt ((n : ℝ) * ((n : ℝ) ^ 2 - 1) / 12) := by
      refine Real.sqrt_pos.mpr ?_
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
      nlinarith
    rw [stdRankVec_apply, div_eq_zero_iff] at hk
    have hnat : (2 : ℝ) * (((σ k : ℕ) + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by
      push_cast; linarith [hk.resolve_right hvar.ne']
    exact_mod_cast hnat
  have ha0 : stdRankVec σ a = 0 := by
    rw [← heq, mcCullaghVec_apply, ite_eq_right ha.1, ite_eq_right ha.2, sub_self, mul_zero]
  have hb0 : stdRankVec σ b = 0 := by
    rw [← heq, mcCullaghVec_apply, ite_eq_right hb.1, ite_eq_right hb.2, sub_self, mul_zero]
  exact hab (σ.injective (Fin.ext (by have := hzero a ha0; have := hzero b hb0; omega)))

end MallowsModel

/-! ### §5.3 von Mises–Fisher distribution -/

section VonMisesFisherModel

variable {ι : Type*}

/-- McCullagh's pairwise unit vector viewed as an element of
`Metric.sphere (0 : EuclideanSpace ℝ ι) 1` for distinct competitors `i ≠ j`. -/
noncomputable def mcCullaghSphereVec [Fintype ι] [DecidableEq ι] {i j : ι} (hij : i ≠ j) :
    Metric.sphere (0 : EuclideanSpace ℝ ι) 1 :=
  ⟨mcCullaghVec i j, mem_sphere_zero_iff_norm.mpr (norm_mcCullaghVec hij)⟩

/-- Ambient Euclidean coercion of `mcCullaghSphereVec`. -/
@[simp, grind =]
theorem mcCullaghSphereVec_coe [Fintype ι] [DecidableEq ι] {i j : ι} (hij : i ≠ j) :
    (mcCullaghSphereVec hij : EuclideanSpace ℝ ι) = mcCullaghVec i j := by
  rfl

/-- Normalized continuous Radon–Nikodym density of
`TauCeti.Probability.vonMisesFisherNaturalMeasure` with natural parameter `κ • lam` relative to
the uniform sphere law. -/
noncomputable def vmfDensity [Fintype ι] (κ : ℝ) (lam : EuclideanSpace ℝ ι)
    (x : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) : ℝ :=
  Real.exp ⟪κ • lam, (x : EuclideanSpace ℝ ι)⟫_ℝ /
    ∫ y : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
      Real.exp ⟪κ • lam, (y : EuclideanSpace ℝ ι)⟫_ℝ
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι)

/-- Definitional unfolding of `vmfDensity`. -/
theorem vmfDensity_def [Fintype ι] (κ : ℝ) (lam : EuclideanSpace ℝ ι)
    (x : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :
    vmfDensity κ lam x =
      Real.exp ⟪κ • lam, (x : EuclideanSpace ℝ ι)⟫_ℝ /
        ∫ y : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
          Real.exp ⟪κ • lam, (y : EuclideanSpace ℝ ι)⟫_ℝ
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι) := by
  rfl

/-- `vonMisesFisherNaturalMeasure (κ • lam)` has density `vmfDensity κ lam` against
`uniformSphereMeasure (EuclideanSpace ℝ ι)`. -/
theorem vmf_naturalMeasure_eq_withDensity [Fintype ι] (κ : ℝ) (lam : EuclideanSpace ℝ ι) :
    TauCeti.Probability.vonMisesFisherNaturalMeasure (κ • lam) =
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι)).withDensity
        fun x ↦ ENNReal.ofReal (vmfDensity κ lam x) :=
  TauCeti.Probability.vonMisesFisherNaturalMeasure_eq_withDensity (κ • lam)

/-- Radon–Nikodym derivative of `vonMisesFisherNaturalMeasure (κ • lam)` equals `vmfDensity κ lam`
almost everywhere under the uniform sphere law. -/
theorem rnDeriv_vmf_naturalMeasure [Fintype ι] (κ : ℝ) (lam : EuclideanSpace ℝ ι) :
    (TauCeti.Probability.vonMisesFisherNaturalMeasure (κ • lam)).rnDeriv
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι)) =ᵐ[
          TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι)]
      fun x ↦ ENNReal.ofReal (vmfDensity κ lam x) :=
  TauCeti.Probability.rnDeriv_vonMisesFisherNaturalMeasure (κ • lam)

/-- Exponent factor `exp (κ * ⟪mcCullaghSphereVec hij, lam⟫)` evaluated at a pairwise unit
vector. -/
theorem vmf_exp_inner_mcCullaghSphereVec [Fintype ι] [DecidableEq ι]
    (κ : ℝ) (lam : EuclideanSpace ℝ ι) {i j : ι} (hij : i ≠ j) :
    Real.exp (κ * ⟪(mcCullaghSphereVec hij : EuclideanSpace ℝ ι), lam⟫_ℝ) =
      Real.exp ((κ / Real.sqrt 2) * (lam i - lam j)) := by
  rw [mcCullaghSphereVec_coe, inner_mcCullaghVec_left]; congr 1; ring

private lemma vmfNormalizer_pos [Fintype ι] [Nonempty ι] (κ : ℝ) (lam : EuclideanSpace ℝ ι) :
    0 < ∫ y : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
      Real.exp ⟪κ • lam, (y : EuclideanSpace ℝ ι)⟫_ℝ
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι) :=
  TauCeti.Probability.integral_exp_inner_uniformSphereMeasure_pos (κ • lam)

/-- Likelihood ratio of the von Mises–Fisher density between opposite McCullagh outcome vectors
`mcCullaghSphereVec hij` and `mcCullaghSphereVec hij.symm`. -/
theorem vmf_density_ratio_mcCullaghSphereVec [Fintype ι] [DecidableEq ι]
    (κ : ℝ) (lam : EuclideanSpace ℝ ι) {i j : ι} (hij : i ≠ j) :
    vmfDensity κ lam (mcCullaghSphereVec hij) /
        vmfDensity κ lam (mcCullaghSphereVec hij.symm) =
      Real.exp (Real.sqrt 2 * κ * (lam i - lam j)) := by
  let _ : Nonempty ι := ⟨i⟩
  rw [vmfDensity_def, vmfDensity_def, div_div_div_cancel_right₀ (vmfNormalizer_pos κ lam).ne',
    mcCullaghSphereVec_coe, mcCullaghSphereVec_coe, real_inner_smul_left, real_inner_smul_left,
    inner_mcCullaghVec_right, inner_mcCullaghVec_right, ← Real.exp_sub]
  congr 1
  have hsqrt : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  field_simp [hsqrt]
  rw [Real.sq_sqrt two_pos.le]; ring

/-- Pairwise normalized von Mises–Fisher density on McCullagh outcome vectors recovers
`btLogProb (fun k ↦ (√2 * κ) * lam k) i j`. -/
theorem vmf_pair_ratio_eq_btLogProb [Fintype ι] [DecidableEq ι]
    (κ : ℝ) (lam : EuclideanSpace ℝ ι) {i j : ι} (hij : i ≠ j) :
    vmfDensity κ lam (mcCullaghSphereVec hij) /
        (vmfDensity κ lam (mcCullaghSphereVec hij) +
          vmfDensity κ lam (mcCullaghSphereVec hij.symm)) =
      btLogProb (fun k ↦ (Real.sqrt 2 * κ) * lam k) i j := by
  let _ : Nonempty ι := ⟨i⟩
  have hp_pos : 0 < vmfDensity κ lam (mcCullaghSphereVec hij.symm) :=
    div_pos (Real.exp_pos _) (vmfNormalizer_pos κ lam)
  have hleft : vmfDensity κ lam (mcCullaghSphereVec hij) /
      (vmfDensity κ lam (mcCullaghSphereVec hij) +
        vmfDensity κ lam (mcCullaghSphereVec hij.symm)) =
      (vmfDensity κ lam (mcCullaghSphereVec hij) /
        vmfDensity κ lam (mcCullaghSphereVec hij.symm)) /
      ((vmfDensity κ lam (mcCullaghSphereVec hij) /
        vmfDensity κ lam (mcCullaghSphereVec hij.symm)) + 1) := by
    field_simp [hp_pos.ne']
  rw [hleft, vmf_density_ratio_mcCullaghSphereVec κ lam hij, btLogProb_def, mul_sub, Real.exp_sub]
  have h1 : Real.exp ((Real.sqrt 2 * κ) * lam j) ≠ 0 := Real.exp_ne_zero _
  have h2 : Real.exp ((Real.sqrt 2 * κ) * lam i) +
      Real.exp ((Real.sqrt 2 * κ) * lam j) ≠ 0 := by positivity
  field_simp

/-- When `2 ≤ Fintype.card ι`, the continuous unit sphere `Metric.sphere (0 : EuclideanSpace ℝ ι) 1`
is uncountable. -/
theorem uncountable_sphere_euclidean [Fintype ι] (hcard : 2 ≤ Fintype.card ι) :
    ¬ (Metric.sphere (0 : EuclideanSpace ℝ ι) 1).Countable := by
  classical
  have hlt : 1 < (Finset.univ : Finset ι).card := by rw [Finset.card_univ]; omega
  obtain ⟨i, _, j, _, hij⟩ := Finset.one_lt_card.mp hlt
  let e₁ : EuclideanSpace ℝ ι := EuclideanSpace.single i 1
  let e₂ : EuclideanSpace ℝ ι := EuclideanSpace.single j 1
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have he₂ : ‖e₂‖ = 1 := by simp [e₂]
  have horth : ⟪e₁, e₂⟫_ℝ = 0 := by
    simp [e₁, e₂, EuclideanSpace.inner_single_left, hij]
  have hnorm : ∀ θ : ℝ, ‖Real.cos θ • e₁ + Real.sin θ • e₂‖ = 1 := fun θ ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_add_sq_real, norm_smul, norm_smul, he₁, he₂,
      Real.norm_eq_abs, Real.norm_eq_abs, real_inner_smul_left, real_inner_smul_right, horth]
    simp only [mul_one, mul_zero, sq_abs, add_zero]
    rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]
  intro hc
  have hmaps : Set.MapsTo (fun θ : ℝ ↦ Real.cos θ • e₁ + Real.sin θ • e₂)
      (Set.Ioo (0 : ℝ) Real.pi) (Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :=
    fun θ _ ↦ mem_sphere_zero_iff_norm.mpr (hnorm θ)
  have hIoo : (Set.Ioo (0 : ℝ) Real.pi).Countable :=
    hmaps.countable_of_injOn (fun α hα β hβ heq ↦ by
      have hinner := congrArg (fun x ↦ ⟪x, e₁⟫_ℝ) heq
      have hhorth' : ⟪e₂, e₁⟫_ℝ = 0 := by rwa [real_inner_comm]
      simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he₁,
        one_pow, mul_one, hhorth', mul_zero, add_zero] at hinner
      exact Real.injOn_cos ⟨hα.1.le, hα.2.le⟩ ⟨hβ.1.le, hβ.2.le⟩ hinner) hc
  have hvol : (volume : Measure ℝ) (Set.Ioo (0 : ℝ) Real.pi) = 0 := hIoo.measure_zero volume
  rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at hvol
  exact Real.pi_pos.not_ge hvol

/-- The set of McCullagh pairwise unit vectors in `Metric.sphere (0 : EuclideanSpace ℝ ι) 1` is
finite whenever `ι` is finite. -/
theorem finite_range_mcCullaghSphereVec [Fintype ι] [DecidableEq ι] :
    {x : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 |
      ∃ i j : ι, ∃ hij : i ≠ j, x = mcCullaghSphereVec hij}.Finite :=
  Set.Finite.subset (Set.finite_range fun p : {p : ι × ι // p.1 ≠ p.2} ↦ mcCullaghSphereVec p.2)
    fun _ ⟨i, j, hij, hx⟩ ↦ ⟨⟨(i, j), hij⟩, hx.symm⟩

/-- Domain separation: when `2 ≤ Fintype.card ι`, there exist unit vectors on the sphere that are
not among the finite set of McCullagh pairwise vectors. -/
theorem exists_sphere_ne_mcCullaghSphereVec [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) :
    ∃ x : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
      ∀ i j : ι, ∀ hij : i ≠ j, x ≠ mcCullaghSphereVec hij := by
  by_contra h
  push Not at h
  have huniv : (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)).Countable :=
    (finite_range_mcCullaghSphereVec (ι := ι)).countable.mono fun x _ ↦ h x
  have hsphere : (Metric.sphere (0 : EuclideanSpace ℝ ι) 1).Countable := by
    convert huniv.image Subtype.val
    ext x; simp
  exact uncountable_sphere_euclidean hcard hsphere

end VonMisesFisherModel

/-! ### §5.4 Cox proportional hazards model -/

section CoxProportionalHazards

/-- Under `HasProportionalHazards μ μ₀ θ` with atomless probability baseline `μ₀`, the
probability measure `μ` is also atomless (`NullSingletonClass μ`). -/
theorem hasProportionalHazards_nullSingletonClass {μ μ₀ : Measure ℝ} {θ : ℝ}
    [IsProbabilityMeasure μ₀] [NullSingletonClass μ₀] [IsProbabilityMeasure μ]
    (h : HasProportionalHazards μ μ₀ θ) :
    NullSingletonClass μ := by
  refine ⟨fun t ↦ ?_⟩
  rw [← continuousAt_survivalFun_iff μ t,
    show survivalFun μ = fun s ↦ survivalFun μ₀ s ^ θ from funext h.survivalFun_eq]
  exact ((Real.continuous_rpow_const h.pos.le).comp
    (continuous_survivalFun_of_noAtoms μ₀)).continuousAt

private lemma bddBelow_survivalFun_le (μ₀ : Measure ℝ) {u : ℝ} (hu : u < 1) :
    BddBelow {t : ℝ | survivalFun μ₀ t ≤ u} := by
  obtain ⟨M, hM⟩ :=
    ((tendsto_survivalFun_atBot μ₀).eventually (eventually_gt_nhds hu)).exists_forall_of_atBot
  refine ⟨M, fun t ht ↦ ?_⟩
  by_contra hlt
  linarith [hM M le_rfl, antitone_survivalFun μ₀ (not_le.mp hlt).le,
    show survivalFun μ₀ t ≤ u from ht]

private lemma exists_survivalFun_eq {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    [NullSingletonClass μ₀] {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    ∃ x : ℝ, survivalFun μ₀ x = u ∧ {t : ℝ | survivalFun μ₀ t ≤ u} = Set.Ici x := by
  have hcont : Continuous (survivalFun μ₀) := continuous_survivalFun_of_noAtoms μ₀
  let A : Set ℝ := {t : ℝ | survivalFun μ₀ t ≤ u}
  have hAne : A.Nonempty :=
    let ⟨t, ht⟩ := ((tendsto_survivalFun_atTop μ₀).eventually (eventually_lt_nhds hu0)).exists
    ⟨t, ht.le⟩
  have hAbdd : BddBelow A := bddBelow_survivalFun_le μ₀ hu1
  let x : ℝ := sInf A
  have hxA : x ∈ A := (isClosed_le hcont continuous_const).csInf_mem hAne hAbdd
  have hx_eq : survivalFun μ₀ x = u := by
    refine le_antisymm hxA ?_
    by_contra hlt
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.mem_nhds_iff.mp (hcont.continuousAt (Iio_mem_nhds (not_le.mp hlt)))
    have hmem : x - δ / 2 ∈ A :=
      (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith)).le
    linarith [csInf_le hAbdd hmem]
  refine ⟨x, hx_eq, Set.ext fun t ↦ ⟨fun ht ↦ csInf_le hAbdd ht, fun ht ↦ ?_⟩⟩
  change survivalFun μ₀ t ≤ u; rw [← hx_eq]; exact antitone_survivalFun μ₀ ht

private lemma measure_survivalFun_nonpos {μ μ₀ : Measure ℝ} {θ : ℝ}
    [IsProbabilityMeasure μ₀] [NullSingletonClass μ₀] [IsProbabilityMeasure μ]
    (h : HasProportionalHazards μ μ₀ θ) :
    μ {t : ℝ | survivalFun μ₀ t ≤ 0} = 0 := by
  let _ : NullSingletonClass μ := hasProportionalHazards_nullSingletonClass h
  let A : Set ℝ := {t : ℝ | survivalFun μ₀ t ≤ 0}
  by_cases hAne : A.Nonempty
  · have hAbdd : BddBelow A := bddBelow_survivalFun_le μ₀ zero_lt_one
    let x : ℝ := sInf A
    have hxA : x ∈ A :=
      (isClosed_le (continuous_survivalFun_of_noAtoms μ₀) continuous_const).csInf_mem hAne hAbdd
    have hx0 : survivalFun μ₀ x = 0 := le_antisymm hxA (survivalFun_nonneg μ₀ x)
    have hAeq : A = Set.Ici x := Set.ext fun t ↦ ⟨fun ht ↦ csInf_le hAbdd ht, fun ht ↦ by
      change survivalFun μ₀ t ≤ 0; rw [← hx0]; exact antitone_survivalFun μ₀ ht⟩
    have hIoi0 : μ (Set.Ioi x) = 0 := by
      have hr : μ.real (Set.Ioi x) = 0 := by
        rw [← survivalFun_eq_measureReal_Ioi, h.survivalFun_eq, hx0, Real.zero_rpow h.pos.ne']
      exact ((ENNReal.toReal_eq_zero_iff _).mp hr).resolve_right (measure_ne_top μ _)
    have hIci0 : μ (Set.Ici x) = 0 := by
      rw [← Set.Ioi_union_left, measure_union (by simp) (measurableSet_singleton x),
        hIoi0, measure_singleton, zero_add]
    change μ A = 0; rw [hAeq, hIci0]
  · change μ A = 0; rw [Set.not_nonempty_iff_eq_empty.mp hAne, measure_empty]

private lemma cdf_map_survivalFun {μ μ₀ : Measure ℝ} {θ : ℝ}
    [IsProbabilityMeasure μ₀] [NullSingletonClass μ₀] [IsProbabilityMeasure μ]
    (h : HasProportionalHazards μ μ₀ θ) (u : ℝ) :
    cdf (μ.map (survivalFun μ₀)) u = if u ≤ 0 then 0 else if u < 1 then u ^ θ else 1 := by
  let _ : NullSingletonClass μ := hasProportionalHazards_nullSingletonClass h
  let _ : IsProbabilityMeasure (μ.map (survivalFun μ₀)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_survivalFun μ₀).aemeasurable).mpr inferInstance
  rw [cdf_eq_real, map_measureReal_apply (measurable_survivalFun μ₀) measurableSet_Iic]
  split_ifs with hu0 hu1
  · have hzero : μ (survivalFun μ₀ ⁻¹' Set.Iic u) = 0 :=
      measure_mono_null (fun _ ht ↦ le_trans ht hu0) (measure_survivalFun_nonpos h)
    simp [Measure.real_def, hzero]
  · obtain ⟨x, hx_eq, hset⟩ := exists_survivalFun_eq (μ₀ := μ₀) (not_le.mp hu0) hu1
    have hpre : survivalFun μ₀ ⁻¹' Set.Iic u = Set.Ici x := hset
    have hIci : μ (Set.Ici x) = μ (Set.Ioi x) := by
      rw [← Set.Ioi_union_left, measure_union (by simp) (measurableSet_singleton x),
        measure_singleton, add_zero]
    rw [hpre, Measure.real_def, hIci, ← Measure.real_def, ← survivalFun_eq_measureReal_Ioi,
      h.survivalFun_eq, hx_eq]
  · have hpre : survivalFun μ₀ ⁻¹' Set.Iic u = Set.univ := by
      ext t; simp [le_trans (survivalFun_le_one μ₀ t) (not_lt.mp hu1)]
    rw [hpre, Measure.real_def, measure_univ, ENNReal.toReal_one]

/-- Pushforward of `μ` along `survivalFun μ₀` when `HasProportionalHazards μ μ₀ θ` agrees with
the `Beta(θ, 1)` power density `θ * u ^ (θ - 1)` on `(0, 1)`. -/
theorem map_survivalFun_eq_withDensity {μ μ₀ : Measure ℝ} {θ : ℝ}
    [IsProbabilityMeasure μ₀] [NullSingletonClass μ₀] [IsProbabilityMeasure μ]
    (h : HasProportionalHazards μ μ₀ θ) :
    μ.map (survivalFun μ₀) =
      (volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity
        (fun u ↦ ENNReal.ofReal (θ * u ^ (θ - 1))) := by
  let ν : Measure ℝ := (volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity
    (fun u ↦ ENNReal.ofReal (θ * u ^ (θ - 1)))
  have hθ : 0 < θ := h.pos
  have hint_eval : ∀ u : ℝ, 0 ≤ u → ∫ x in (0 : ℝ)..u, θ * x ^ (θ - 1) = u ^ θ := fun u _ ↦ by
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : -1 < θ - 1)), Real.zero_rpow (by linarith)]
    have hθ1 : θ - 1 + 1 = θ := by ring
    rw [hθ1, sub_zero]; field_simp [hθ.ne']
  have hν_Ioo : ∀ s : Set ℝ, MeasurableSet s → s ⊆ Set.Ioo (0 : ℝ) 1 →
      ν s = ENNReal.ofReal (∫ u in s, θ * u ^ (θ - 1)) := by
    intro s hs hsub
    have hnn : 0 ≤ᵐ[volume.restrict s] fun u : ℝ ↦ θ * u ^ (θ - 1) :=
      ae_restrict_of_forall_mem hs fun u hu ↦ mul_nonneg hθ.le (Real.rpow_nonneg (hsub hu).1.le _)
    have hint_s : IntegrableOn (fun u : ℝ ↦ θ * u ^ (θ - 1)) s :=
      (((intervalIntegral.intervalIntegrable_rpow' (r := θ - 1) (a := 0) (b := 1)
        (by linarith)).const_mul θ).1).mono_set (hsub.trans Set.Ioo_subset_Ioc_self)
    dsimp [ν]
    rw [withDensity_apply _ hs, Measure.restrict_restrict hs, Set.inter_eq_left.mpr hsub,
      integral_eq_lintegral_of_nonneg_ae hnn hint_s.aestronglyMeasurable, ENNReal.ofReal_toReal]
    exact (lintegral_ofReal_ne_top_iff_integrable hint_s.aestronglyMeasurable hnn).mpr hint_s
  have hν_restrict : ∀ s : Set ℝ, MeasurableSet s → ν s = ν (s ∩ Set.Ioo (0 : ℝ) 1) := by
    intro s hs; dsimp [ν]
    rw [withDensity_apply _ hs, withDensity_apply _ (hs.inter measurableSet_Ioo),
      Measure.restrict_restrict hs, Measure.restrict_restrict (hs.inter measurableSet_Ioo),
      Set.inter_assoc, Set.inter_self]
  have hν_Ioo1 : ν (Set.Ioo (0 : ℝ) 1) = 1 := by
    rw [hν_Ioo _ measurableSet_Ioo Subset.rfl, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, hint_eval 1 zero_le_one, Real.one_rpow,
      ENNReal.ofReal_one]
  have hν_univ : ν Set.univ = 1 := by
    rw [hν_restrict Set.univ MeasurableSet.univ, Set.univ_inter, hν_Ioo1]
  let _ : IsProbabilityMeasure ν := ⟨hν_univ⟩
  let _ : IsProbabilityMeasure (μ.map (survivalFun μ₀)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_survivalFun μ₀).aemeasurable).mpr inferInstance
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun u ↦ ?_)
  rw [cdf_map_survivalFun h u, cdf_eq_real, Measure.real_def, hν_restrict _ measurableSet_Iic]
  split_ifs with hu0 hu1
  · have hemp : Set.Iic u ∩ Set.Ioo (0 : ℝ) 1 = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun x ⟨hxu, hx0, _⟩ ↦ by have : x ≤ u := hxu; have : 0 < x := hx0; linarith
    rw [hemp, measure_empty, ENNReal.toReal_zero]
  · have hu0' : 0 < u := not_le.mp hu0
    have hsub : Set.Iic u ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioc (0 : ℝ) u := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
      exact ⟨fun ⟨hxu, hx0, _⟩ ↦ ⟨hx0, hxu⟩, fun ⟨hx0, hxu⟩ ↦ ⟨hxu, hx0, hxu.trans_lt hu1⟩⟩
    rw [hsub, hν_Ioo _ measurableSet_Ioc (Set.Ioc_subset_Ioo_right hu1),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun x hx ↦
        mul_nonneg hθ.le (Real.rpow_nonneg hx.1.le _)),
      ← intervalIntegral.integral_of_le hu0'.le, hint_eval u hu0'.le]
  · have hsub : Set.Iic u ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 :=
      Set.inter_eq_right.mpr fun _ hx ↦ hx.2.le.trans (not_lt.mp hu1)
    rw [hsub, hν_Ioo1, ENNReal.toReal_one]

/-- General Cox proportional hazards discriminal theorem: for any atomless baseline probability law
`μ₀` and independent survival times `T_i ~ μ_i`, `T_j ~ μ_j` satisfying
`HasProportionalHazards μ_i μ₀ (π i)` and `HasProportionalHazards μ_j μ₀ (π j)`,
`P(T_i < T_j) = π i / (π i + π j) = btProb π i j`. -/
theorem cox_discriminal_btProb {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ₀ μ_i μ_j : Measure ℝ} [IsProbabilityMeasure μ₀] [NullSingletonClass μ₀]
    [IsProbabilityMeasure μ_i] [IsProbabilityMeasure μ_j]
    {π : ι → ℝ} {i j : ι}
    (hi : HasProportionalHazards μ_i μ₀ (π i)) (hj : HasProportionalHazards μ_j μ₀ (π j))
    {T_i T_j : Ω → ℝ} (hindep : IndepFun T_i T_j P)
    (hTi : HasLaw T_i μ_i P) (hTj : HasLaw T_j μ_j P) :
    P.real {ω | T_i ω < T_j ω} = btProb π i j := by
  let _ : IsFiniteMeasure P := hTi.isFiniteMeasure
  let _ : NullSingletonClass μ_i := hasProportionalHazards_nullSingletonClass hi
  have hprod : HasLaw (fun ω ↦ (T_i ω, T_j ω)) (μ_i.prod μ_j) P := hindep.hasLaw_prod hTi hTj
  have hmeasLt : MeasurableSet {z : ℝ × ℝ | z.1 < z.2} :=
    measurableSet_lt measurable_fst measurable_snd
  have hP_eq : P.real {ω | T_i ω < T_j ω} = ∫ y, (1 - survivalFun μ₀ y ^ π i) ∂μ_j := by
    rw [hprod.measureReal_eq hmeasLt, Measure.real_def, Measure.prod_apply_symm hmeasLt]
    have hinner : ∀ y : ℝ, μ_i ((fun x ↦ (x, y)) ⁻¹' {z : ℝ × ℝ | z.1 < z.2}) =
        ENNReal.ofReal (1 - survivalFun μ₀ y ^ π i) := fun y ↦ by
      have hset : (fun x ↦ (x, y)) ⁻¹' {z : ℝ × ℝ | z.1 < z.2} = Set.Iio y := by ext x; simp
      have hIio : μ_i (Set.Iio y) = μ_i (Set.Iic y) := by
        rw [← Set.Iio_union_right, measure_union (by simp) (measurableSet_singleton y),
          measure_singleton, add_zero]
      rw [hset, hIio, ← ofReal_cdf μ_i y,
        show (cdf μ_i y : ℝ) = 1 - survivalFun μ_i y by rw [survivalFun_def]; ring,
        hi.survivalFun_eq y]
    simp_rw [hinner]
    have hnn : 0 ≤ᵐ[μ_j] fun y : ℝ ↦ 1 - survivalFun μ₀ y ^ π i := ae_of_all _ fun y ↦
      sub_nonneg.mpr (Real.rpow_le_one (survivalFun_nonneg μ₀ y)
        (survivalFun_le_one μ₀ y) hi.pos.le)
    have hint_g : Integrable (fun y : ℝ ↦ 1 - survivalFun μ₀ y ^ π i) μ_j :=
      Integrable.of_bound (Measurable.aestronglyMeasurable (measurable_const.sub
        ((measurable_survivalFun μ₀).pow_const _))) 1 (ae_of_all _ fun y ↦ by
        have h0 : 0 ≤ 1 - survivalFun μ₀ y ^ π i := sub_nonneg.mpr
          (Real.rpow_le_one (survivalFun_nonneg μ₀ y) (survivalFun_le_one μ₀ y) hi.pos.le)
        rw [Real.norm_of_nonneg h0]
        exact sub_le_self 1 (Real.rpow_nonneg (survivalFun_nonneg μ₀ y) _))
    exact (integral_eq_lintegral_of_nonneg_ae hnn hint_g.aestronglyMeasurable).symm
  have hg_meas : AEStronglyMeasurable (fun u : ℝ ↦ 1 - u ^ π i) (μ_j.map (survivalFun μ₀)) :=
    (measurable_const.sub (measurable_id.pow_const _)).aestronglyMeasurable
  have hρ_meas : AEMeasurable (fun u : ℝ ↦ π j * u ^ (π j - 1))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (measurable_const.mul (measurable_id.pow_const _)).aemeasurable
  have hρ_nn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] fun u : ℝ ↦ π j * u ^ (π j - 1) :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦
      mul_nonneg hj.pos.le (Real.rpow_nonneg hu.1.le _)
  rw [hP_eq, ← integral_map (measurable_survivalFun μ₀).aemeasurable hg_meas,
    map_survivalFun_eq_withDensity hj,
    TauCeti.Probability.integral_withDensity_ofReal hρ_meas hρ_nn]
  simp_rw [smul_eq_mul]
  have hcongr : ∫ u in Set.Ioo (0 : ℝ) 1, (π j * u ^ (π j - 1)) * (1 - u ^ π i) =
      ∫ u in Set.Ioo (0 : ℝ) 1, (π j * u ^ (π j - 1) - π j * u ^ (π i + π j - 1)) :=
    setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
      rw [mul_sub, mul_one, mul_assoc, ← Real.rpow_add hu.1]; congr 2; ring
  have hint1 : IntegrableOn (fun u : ℝ ↦ π j * u ^ (π j - 1)) (Set.Ioo (0 : ℝ) 1) :=
    (((intervalIntegral.intervalIntegrable_rpow' (r := π j - 1) (a := 0) (b := 1)
      (by linarith [hj.pos])).const_mul (π j)).1).mono_set Set.Ioo_subset_Ioc_self
  have hint2 : IntegrableOn (fun u : ℝ ↦ π j * u ^ (π i + π j - 1)) (Set.Ioo (0 : ℝ) 1) :=
    (((intervalIntegral.intervalIntegrable_rpow' (r := π i + π j - 1) (a := 0) (b := 1)
      (by linarith [hi.pos, hj.pos])).const_mul (π j)).1).mono_set Set.Ioo_subset_Ioc_self
  rw [hcongr, integral_sub hint1 hint2, ← integral_Ioc_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith [hj.pos])),
    integral_rpow (Or.inl (by linarith [hi.pos, hj.pos])),
    Real.one_rpow, Real.one_rpow,
    Real.zero_rpow (by linarith [hj.pos]), Real.zero_rpow (by linarith [hi.pos, hj.pos]),
    btProb_def]
  have hpow1 : π j - 1 + 1 = π j := by ring
  have hpow2 : π i + π j - 1 + 1 = π i + π j := by ring
  rw [hpow1, hpow2]
  have hpi : π i ≠ 0 := hi.pos.ne'
  have hpj : π j ≠ 0 := hj.pos.ne'
  have hpij : π i + π j ≠ 0 := (add_pos hi.pos hj.pos).ne'
  field_simp; ring

private lemma continuousOn_intervalIntegral_of_continuousOn {h : ℝ → ℝ}
    (hc : ContinuousOn h (Set.Ici 0)) :
    ContinuousOn (fun t : ℝ ↦ ∫ x in (0 : ℝ)..t, h x) (Set.Ici 0) := fun t ht ↦ by
  have ht0 : 0 ≤ t := ht
  have h01 : 0 ≤ t + 1 := by linarith
  have hsub : Set.uIcc (0 : ℝ) (t + 1) ⊆ Set.Ici 0 := by
    rw [Set.uIcc_of_le h01]; exact Set.Icc_subset_Ici_self
  have hint : IntervalIntegrable h volume 0 (t + 1) := (hc.mono hsub).intervalIntegrable
  have hIcc : ContinuousOn (fun s : ℝ ↦ ∫ x in (0 : ℝ)..s, h x) (Set.Icc 0 (t + 1)) := by
    have h' := intervalIntegral.continuousOn_primitive_interval' hint Set.left_mem_uIcc
    rwa [Set.uIcc_of_le h01] at h'
  have hnhds : Set.Icc 0 (t + 1) ∈ 𝓝[Set.Ici 0] t := mem_nhdsWithin.mpr
    ⟨Set.Iio (t + 1), isOpen_Iio, Set.mem_Iio.mpr (lt_add_one t), fun _ ⟨hy1, hy2⟩ ↦ ⟨hy2, hy1.le⟩⟩
  exact (hIcc t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin hnhds

/-- Normalization of a smooth Cox hazard density on `(0, ∞)`: if `h` is continuous and
nonnegative on `[0, ∞)` with `∫₀^∞ h = ∞` and `0 < c`, then
`∫ t in Ioi 0, h t * c * exp (-∫ x in 0..t, h x * c) = 1`. -/
theorem cox_smooth_hazard_density_integral {h : ℝ → ℝ} (hc : ContinuousOn h (Set.Ici 0))
    (hnn : ∀ t ≥ 0, 0 ≤ h t) (hdiv : Tendsto (fun t ↦ ∫ x in (0 : ℝ)..t, h x) atTop atTop)
    {c : ℝ} (hcpos : 0 < c) :
    IntegrableOn (fun t ↦ h t * c * Real.exp (-∫ x in (0 : ℝ)..t, h x * c)) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), h t * c * Real.exp (-∫ x in (0 : ℝ)..t, h x * c) = 1 := by
  let H : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..t, h x
  let g : ℝ → ℝ := fun t ↦ -Real.exp (-c * H t)
  have hHcont : ContinuousWithinAt H (Set.Ici 0) 0 :=
    continuousOn_intervalIntegral_of_continuousOn hc 0 Set.self_mem_Ici
  have hgcont : ContinuousWithinAt g (Set.Ici 0) 0 :=
    ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).neg.continuousAt).comp_continuousWithinAt hHcont
  have hgderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt g (h t * c * Real.exp (-∫ x in (0 : ℝ)..t, h x * c)) t := fun t ht ↦ by
    have ht0 : 0 < t := ht
    have hint : IntervalIntegrable h volume 0 t :=
      (hc.mono (Set.uIcc_of_le ht0.le ▸ Set.Icc_subset_Ici_self)).intervalIntegrable
    have hcont_Ioi : ∀ x ∈ Set.Ioi (0 : ℝ), ContinuousAt h x := fun x hx ↦
      (hc x (LT.lt.le hx)).continuousAt
        (mem_nhds_iff.mpr ⟨Set.Ioi 0, Set.Ioi_subset_Ici_self, isOpen_Ioi, hx⟩)
    have hHderiv : HasDerivAt H (h t) t := intervalIntegral.integral_hasDerivAt_right hint
      (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi hcont_Ioi t ht0) (hcont_Ioi t ht0)
    have hexp : HasDerivAt g (-(Real.exp (-c * H t) * (-c * h t))) t :=
      (hHderiv.const_mul (-c)).exp.neg
    refine hexp.congr_deriv ?_
    rw [show ∫ x in (0 : ℝ)..t, h x * c = c * H t by
      rw [intervalIntegral.integral_mul_const, mul_comm], ← neg_mul]
    ring
  have hgpos : ∀ t ∈ Set.Ioi (0 : ℝ),
      0 ≤ h t * c * Real.exp (-∫ x in (0 : ℝ)..t, h x * c) :=
    fun t ht ↦ mul_nonneg (mul_nonneg (hnn t ht.le) hcpos.le) (Real.exp_pos _).le
  have hglim : Tendsto g atTop (𝓝 0) := by
    simpa [g] using (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hcpos) hdiv)).neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hgcont hgderiv hgpos hglim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hgcont hgderiv hgpos hglim]; simp [g, H]

/-- Smooth Cox proportional hazards integral identity:
`∫₀^∞ (1 - exp (-∫₀^t h(x)π_i dx)) * h(t)π_j exp (-∫₀^t h(x)π_j dx) dt = btProb π i j`. -/
theorem cox_smooth_hazard_integral {ι : Type*} {h : ℝ → ℝ}
    (hc : ContinuousOn h (Set.Ici 0)) (hnn : ∀ t ≥ 0, 0 ≤ h t)
    (hdiv : Tendsto (fun t ↦ ∫ x in (0 : ℝ)..t, h x) atTop atTop)
    {π : ι → ℝ} {i j : ι} (hπi : 0 < π i) (hπj : 0 < π j) :
    ∫ t in Set.Ioi (0 : ℝ),
        (1 - Real.exp (-∫ x in (0 : ℝ)..t, h x * π i)) *
          (h t * π j * Real.exp (-∫ x in (0 : ℝ)..t, h x * π j)) =
      btProb π i j := by
  obtain ⟨hint_j, hval_j⟩ := cox_smooth_hazard_density_integral hc hnn hdiv hπj
  obtain ⟨hint_ij, hval_ij⟩ := cox_smooth_hazard_density_integral hc hnn hdiv (add_pos hπi hπj)
  have hij : π i + π j ≠ 0 := (add_pos hπi hπj).ne'
  have heq : (fun t ↦ h t * π j * Real.exp (-∫ x in (0 : ℝ)..t, h x * (π i + π j))) =
      fun t ↦ (π j / (π i + π j)) *
        (h t * (π i + π j) * Real.exp (-∫ x in (0 : ℝ)..t, h x * (π i + π j))) := by
    ext t
    rw [show (π j / (π i + π j)) *
        (h t * (π i + π j) * Real.exp (-∫ x in (0 : ℝ)..t, h x * (π i + π j))) =
      h t * ((π j / (π i + π j)) * (π i + π j)) *
        Real.exp (-∫ x in (0 : ℝ)..t, h x * (π i + π j)) by ring, div_mul_cancel₀ _ hij]
  have hint_scaled :
      IntegrableOn (fun t ↦ h t * π j * Real.exp (-∫ x in (0 : ℝ)..t, h x * (π i + π j)))
        (Set.Ioi 0) := by
    rw [heq]; exact hint_ij.const_mul _
  have hval_scaled :
      ∫ t in Set.Ioi (0 : ℝ), h t * π j * Real.exp (-∫ x in (0 : ℝ)..t, h x * (π i + π j)) =
        π j / (π i + π j) := by
    rw [heq, integral_const_mul, hval_ij, mul_one]
  have hsplit : (fun t ↦ (1 - Real.exp (-∫ x in (0 : ℝ)..t, h x * π i)) *
      (h t * π j * Real.exp (-∫ x in (0 : ℝ)..t, h x * π j))) =
      fun t ↦ h t * π j * Real.exp (-∫ x in (0 : ℝ)..t, h x * π j) -
        h t * π j * Real.exp (-∫ x in (0 : ℝ)..t, h x * (π i + π j)) := by
    ext t
    rw [sub_mul, one_mul]
    congr 1
    have hadd_int : (∫ x in (0 : ℝ)..t, h x * (π i + π j)) =
        (∫ x in (0 : ℝ)..t, h x * π i) + ∫ x in (0 : ℝ)..t, h x * π j := by
      simp_rw [intervalIntegral.integral_mul_const]; ring
    rw [hadd_int, neg_add, Real.exp_add]; ring
  rw [hsplit, integral_sub hint_j hint_scaled, hval_j, hval_scaled, btProb_def]
  field_simp [hij]; ring

/-- Stratified Cox partial-likelihood contribution: in a match stratum between competitors `i` and
`j` with `t 0 < t 1` (`T_i < T_j`), the Breslow–Cox risk-set weight and exponentiated partial
log-likelihood both equal `btLogProb lam i j`. -/
theorem cox_stratified_match_factor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : EuclideanSpace ℝ ι) {t : Fin 2 → ℝ} (ht : t 0 < t 1) (i j : ι) :
    let z : Fin 2 → EuclideanSpace ℝ ι := ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
    coxRiskWeight t z lam 0 0 = btLogProb lam i j ∧
      Real.exp (coxPartialLogLikelihood t ![true, false] z lam) = btLogProb lam i j := by
  intro z
  have hR0 : coxRiskSet t 0 = Finset.univ := by
    ext a; fin_cases a <;> simp [mem_coxRiskSet_iff, ht.le]
  have hinner0 : ⟪lam, z 0⟫_ℝ = lam i := by simp [z, EuclideanSpace.inner_single_right]
  have hinner1 : ⟪lam, z 1⟫_ℝ = lam j := by simp [z, EuclideanSpace.inner_single_right]
  have hsum : coxRiskSum t z lam 0 = Real.exp (lam i) + Real.exp (lam j) := by
    rw [coxRiskSum_def, hR0, Fin.sum_univ_two, hinner0, hinner1]
  have hwt : coxRiskWeight t z lam 0 0 = btLogProb lam i j := by
    rw [coxRiskWeight_of_mem (mem_coxRiskSet_self t 0), hinner0, hsum, btLogProb_def]
  have hfilt : (Finset.univ.filter fun a : Fin 2 ↦ (![true, false] : Fin 2 → Bool) a = true) =
      {0} := by ext a; fin_cases a <;> simp
  have hll : coxPartialLogLikelihood t ![true, false] z lam =
      lam i - Real.log (Real.exp (lam i) + Real.exp (lam j)) := by
    rw [coxPartialLogLikelihood_def, hfilt, Finset.sum_singleton, hinner0, hsum]
  exact ⟨hwt, by rw [hll, Real.exp_sub, Real.exp_log (by positivity), btLogProb_def]⟩

/-- Multiplicative-strength version of `cox_stratified_match_factor` for `0 < π`. -/
theorem cox_stratified_match_factor_btProb {ι : Type*} [Fintype ι] [DecidableEq ι]
    {π : ι → ℝ} (hπ : ∀ k, 0 < π k) {t : Fin 2 → ℝ} (ht : t 0 < t 1) (i j : ι) :
    let lam : EuclideanSpace ℝ ι := WithLp.toLp 2 fun k ↦ Real.log (π k)
    let z : Fin 2 → EuclideanSpace ℝ ι := ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
    Real.exp (coxPartialLogLikelihood t ![true, false] z lam) = btProb π i j := by
  intro lam z
  rw [(cox_stratified_match_factor lam ht i j).2]
  exact btLogProb_log (hπ i) (hπ j)

end CoxProportionalHazards

/-! ### §5.5 Network models -/

section NetworkModels

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Directed edge presence probability `P(Y_{ij} = 1) = exp(δ_i + γ_j + f_{ij}) /
(1 + exp(δ_i + γ_j + f_{ij}))` in the logistic network model. -/
theorem network_edge_prob_one {Y_ij : Ω → ℕ} (δ γ : ι → ℝ) (f : ι → ι → ℝ) {i j : ι}
    (hY : HasLaw Y_ij Ber((1 : ℕ), 0, unitInterval.sigmoid (δ i + γ j + f i j)) P) :
    P.real {ω | Y_ij ω = 1} =
      Real.exp (δ i + γ j + f i j) / (1 + Real.exp (δ i + γ j + f i j)) := by
  rw [bernoulli_prob_one hY]; exact sigmoid_eq_exp_div_one_add _

/-- Joint probability `P(Y_{ij} = 1, Y_{ji} = 0)` of a strictly one-way directed edge `i → j`
under conditional independence and symmetric dyad propensity `f i j = f j i`. -/
theorem network_joint_one_zero {Y_ij Y_ji : Ω → ℕ} {δ γ : ι → ℝ} {f : ι → ι → ℝ} {i j : ι}
    (hf : f i j = f j i) (hindep : IndepFun Y_ij Y_ji P)
    (hYij : HasLaw Y_ij Ber((1 : ℕ), 0, unitInterval.sigmoid (δ i + γ j + f i j)) P)
    (hYji : HasLaw Y_ji Ber((1 : ℕ), 0, unitInterval.sigmoid (δ j + γ i + f j i)) P) :
    P.real {ω | Y_ij ω = 1 ∧ Y_ji ω = 0} =
      Real.exp (δ i + γ j + f i j) /
        ((1 + Real.exp (δ i + γ j + f i j)) * (1 + Real.exp (δ j + γ i + f i j))) := by
  rw [← hf] at hYji
  exact logistic_bernoulli_joint_one_zero hindep hYij hYji

/-- Probability `P(Y_{ij} + Y_{ji} = 1)` of an asymmetric dyad between `i` and `j`. -/
theorem network_sum_one_prob {Y_ij Y_ji : Ω → ℕ} {δ γ : ι → ℝ} {f : ι → ι → ℝ} {i j : ι}
    (hf : f i j = f j i) (hindep : IndepFun Y_ij Y_ji P)
    (hYij : HasLaw Y_ij Ber((1 : ℕ), 0, unitInterval.sigmoid (δ i + γ j + f i j)) P)
    (hYji : HasLaw Y_ji Ber((1 : ℕ), 0, unitInterval.sigmoid (δ j + γ i + f j i)) P) :
    P.real {ω | Y_ij ω + Y_ji ω = 1} =
      (Real.exp (δ i + γ j + f i j) + Real.exp (δ j + γ i + f i j)) /
        ((1 + Real.exp (δ i + γ j + f i j)) * (1 + Real.exp (δ j + γ i + f i j))) := by
  rw [← hf] at hYji
  exact logistic_bernoulli_sum_one_prob hindep hYij hYji

/-- The asymmetric dyad event `Y_{ij} + Y_{ji} = 1` has strictly positive probability. -/
theorem network_sum_one_prob_pos {Y_ij Y_ji : Ω → ℕ} {δ γ : ι → ℝ} {f : ι → ι → ℝ} {i j : ι}
    (hf : f i j = f j i) (hindep : IndepFun Y_ij Y_ji P)
    (hYij : HasLaw Y_ij Ber((1 : ℕ), 0, unitInterval.sigmoid (δ i + γ j + f i j)) P)
    (hYji : HasLaw Y_ji Ber((1 : ℕ), 0, unitInterval.sigmoid (δ j + γ i + f j i)) P) :
    0 < P.real {ω | Y_ij ω + Y_ji ω = 1} := by
  rw [network_sum_one_prob hf hindep hYij hYji]; positivity

/-- Conditioning on an asymmetric dyad (`Y_{ij} + Y_{ji} = 1`) cancels the symmetric term
`f i j = f j i` and reduces the directed network model to `btLogProb (fun k ↦ δ k - γ k) i j`
(`= btProb (fun k ↦ exp (δ k - γ k)) i j`). -/
theorem network_cond_eq_btLogProb {Y_ij Y_ji : Ω → ℕ} {δ γ : ι → ℝ} {f : ι → ι → ℝ} {i j : ι}
    (hf : f i j = f j i) (hindep : IndepFun Y_ij Y_ji P)
    (hYij : HasLaw Y_ij Ber((1 : ℕ), 0, unitInterval.sigmoid (δ i + γ j + f i j)) P)
    (hYji : HasLaw Y_ji Ber((1 : ℕ), 0, unitInterval.sigmoid (δ j + γ i + f j i)) P) :
    P.real {ω | Y_ij ω = 1 ∧ Y_ji ω = 0} / P.real {ω | Y_ij ω + Y_ji ω = 1} =
      btLogProb (fun k ↦ δ k - γ k) i j ∧
    P.real {ω | Y_ij ω = 1 ∧ Y_ji ω = 0} / P.real {ω | Y_ij ω + Y_ji ω = 1} =
      btProb (fun k ↦ Real.exp (δ k - γ k)) i j := by
  have hratio : P.real {ω | Y_ij ω = 1 ∧ Y_ji ω = 0} / P.real {ω | Y_ij ω + Y_ji ω = 1} =
      btLogProb (fun k ↦ δ k - γ k) i j := by
    rw [network_joint_one_zero hf hindep hYij hYji, network_sum_one_prob hf hindep hYij hYji,
      btLogProb_def]
    have h1 : 1 + Real.exp (δ i + γ j + f i j) ≠ 0 := by positivity
    have h2 : 1 + Real.exp (δ j + γ i + f i j) ≠ 0 := by positivity
    have h3 : Real.exp (δ i + γ j + f i j) + Real.exp (δ j + γ i + f i j) ≠ 0 := by positivity
    have h4 : Real.exp (δ i - γ i) + Real.exp (δ j - γ j) ≠ 0 := by positivity
    have hcancel :
        Real.exp (δ i + γ j + f i j) * (Real.exp (δ i - γ i) + Real.exp (δ j - γ j)) =
          (Real.exp (δ i + γ j + f i j) + Real.exp (δ j + γ i + f i j)) *
            Real.exp (δ i - γ i) := by
      have hexp1 : Real.exp (δ i + γ j + f i j) * Real.exp (δ j - γ j) =
          Real.exp (δ j + γ i + f i j) * Real.exp (δ i - γ i) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [mul_add, add_mul, hexp1]
    field_simp
    exact hcancel
  exact ⟨hratio, hratio.trans (btLogProb_eq_btProb_exp _ i j)⟩

/-- Euclidean latent-space pairwise distance `‖z i - z j‖` (Hoff, Raftery, and Handcock 2002). -/
noncomputable def latentSpaceDist {κ : Type*} [Fintype κ]
    (z : ι → EuclideanSpace ℝ κ) (i j : ι) : ℝ :=
  ‖z i - z j‖

/-- Definitional unfolding of `latentSpaceDist`. -/
theorem latentSpaceDist_def {κ : Type*} [Fintype κ]
    (z : ι → EuclideanSpace ℝ κ) (i j : ι) :
    latentSpaceDist z i j = ‖z i - z j‖ := by
  rfl

/-- Symmetry of the Euclidean latent-space distance (`f i j = f j i`). -/
theorem latentSpaceDist_symm {κ : Type*} [Fintype κ]
    (z : ι → EuclideanSpace ℝ κ) (i j : ι) :
    latentSpaceDist z i j = latentSpaceDist z j i :=
  norm_sub_rev (z i) (z j)

/-- Triangle inequality for the Euclidean latent-space distance. -/
theorem latentSpaceDist_triangle {κ : Type*} [Fintype κ]
    (z : ι → EuclideanSpace ℝ κ) (i j k : ι) :
    latentSpaceDist z i j ≤ latentSpaceDist z i k + latentSpaceDist z k j :=
  norm_sub_le_norm_sub_add_norm_sub (z i) (z k) (z j)

/-- Latent-space specialization of `network_cond_eq_btLogProb` with `f = latentSpaceDist z`. -/
theorem network_latentSpace_cond_eq_btLogProb {κ : Type*} [Fintype κ] {Y_ij Y_ji : Ω → ℕ}
    {δ γ : ι → ℝ} (z : ι → EuclideanSpace ℝ κ) {i j : ι} (hindep : IndepFun Y_ij Y_ji P)
    (hYij : HasLaw Y_ij Ber((1 : ℕ), 0,
      unitInterval.sigmoid (δ i + γ j + latentSpaceDist z i j)) P)
    (hYji : HasLaw Y_ji Ber((1 : ℕ), 0,
      unitInterval.sigmoid (δ j + γ i + latentSpaceDist z j i)) P) :
    P.real {ω | Y_ij ω = 1 ∧ Y_ji ω = 0} / P.real {ω | Y_ij ω + Y_ji ω = 1} =
      btLogProb (fun k ↦ δ k - γ k) i j :=
  (network_cond_eq_btLogProb (latentSpaceDist_symm z i j) hindep hYij hYji).1

end NetworkModels

end Papers.arxiv_2312_13619
