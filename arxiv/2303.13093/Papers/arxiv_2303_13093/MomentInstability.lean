module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liu Ziyin, Botao Li, Tomer Galanti,
   Masahito Ueda, "Type-II Saddles and Probabilistic Stability of Stochastic Gradient Descent",
   arXiv:2303.13093 (v1), https://arxiv.org/abs/2303.13093. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2303_13093.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Moment Instability and Zero-Volume Stability at Saddle Points

This module formalizes Theorem 2, Proposition 2, and the threshold erratum counterexample from
Ziyin, Li, Galanti,
and Ueda, *Type-II Saddles and Probabilistic Stability of Stochastic Gradient Descent*
(`arXiv:2303.13093v1`, Section 4.3 and Appendix B.2):

1. **Insufficiency of $L_p$-norm stability (Theorem 2, Part 1)**: on an explicit two-point
   equiprobable Bernoulli process over `(ℕ → Bool, bernoulliProductMeasure)` with step Hessians
   `h_t ∈ {1 / λ, c₀}` where `c₀ = (1 + 3 ^ (1 / p)) / λ`, the iterates collapse to `θ^*` with
   probability `1 - 2 ^ (-t) → 1` (hence `IsProbabilisticallyStable`), while the $p$-th moment
   grows as `‖θ₀ - θ^*‖^p * (3 / 2)^t → +∞` (hence `¬ IsLpStable`).
2. **Threshold erratum witness (`errata_half_threshold_counterexample`)**: in Appendix B.2, the
   source writes $|1 - \lambda c_0|^p > 1/2$ instead of $|1 - \lambda c_0|^p > 2$; for
   $\lambda = 1$, $p = 1$, and $c_0 = 0$, we have $|1 - \lambda c_0|^1 = 1 > 1/2$ yet
   $\mathbb{E}[\|\theta_t - \theta^*\|^1] = \|\theta_0 - \theta^*\| (1/2)^t \to 0$, so `IsLpStable`
   actually holds.
3. **Divergence along strict saddle escape directions (Proposition 2)**: for independent step
   Hessians with expectation $H$, $\mathbb{E}[\theta_t - \theta^*] = (I - \lambda H)^t(\theta_0 -
   \theta^*)$. Whenever $H$ has a negative eigenvalue $\mu < 0$ with eigenvector $v \ne 0$,
   choosing $\theta_0$ overlapping with $v$ ($\langle v, \theta_0 - \theta^* \rangle \ne 0$) makes
   the expected iterate diverge exponentially for every $\lambda > 0$, so by Jensen's inequality no
   convex coercive distance (and no $L_p$ moment for $p \ge 1$) converges to $0$.
4. **Lebesgue measure zero of $L_p$-stable initializations (Theorem 2, Part 2)**: for any strict
   saddle and $p \ge 1$, every $L_p$-stable initialization $\theta_0$ lies in the proper affine
   hyperplane $\theta^* + \{v\}^\perp$, which has additive Haar (Lebesgue) measure zero.

## Main declarations

- `Papers.arxiv_2303_13093.twoPointStepCoeff`: two-point scalar Hessian coefficient
  `if b then 1 / λ else c₀`.
- `Papers.arxiv_2303_13093.twoPointStepHessian`: isotropic two-point random step Hessian on `E`.
- `Papers.arxiv_2303_13093.twoPoint_isProbabilisticallyStable`: probabilistic stability of the
  two-point process for every `c₀ : ℝ`.
- `Papers.arxiv_2303_13093.integral_norm_rpow_twoPoint`: exact $p$-th moment formula
  `‖θ₀ - θ^*‖^p * (|1 - λ c₀|^p / 2)^t`.
- `Papers.arxiv_2303_13093.exists_probabilisticallyStable_not_isLpStable`: Theorem 2, Part 1.
- `Papers.arxiv_2303_13093.errata_half_threshold_counterexample`: counterexample to the
  printed $|1 - \lambda c_0|^p > 1/2$ condition.
- `Papers.arxiv_2303_13093.integral_linearizedSGDIterate_sub`: expected iterate recursion
  $\mathbb{E}[\theta_t - \theta^*] = (I - \lambda H)^t (\theta_0 - \theta^*)$.
- `Papers.arxiv_2303_13093.not_tendsto_integral_convex_dist_of_escape_dir`: Proposition 2 for
  general linear-coercive convex distances.
- `Papers.arxiv_2303_13093.exists_init_not_tendsto_integral_convex_dist`: Proposition 2 in
  existential-first quantifier order for coercive convex distances.
- `Papers.arxiv_2303_13093.not_isLpStable_of_escape_dir`: Proposition 2 for $L_p$ moments
  (`p ≥ 1`).
- `Papers.arxiv_2303_13093.addHaar_setOf_isLpStable_eq_zero`: Theorem 2, Part 2 for any
  additive Haar measure on a finite-dimensional real inner product space.
- `Papers.arxiv_2303_13093.volume_setOf_isLpStable_eq_zero`: Theorem 2, Part 2 for Lebesgue
  `volume`.
- `Papers.arxiv_2303_13093.exists_strictSaddle_volume_isLpStable_zero`: unconditional
  non-degenerate joint-hypothesis witness on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

Corresponds to `version5_arxiv.tex` (`arXiv:2303.13093v1`):
- Theorem 2, Part 1 (`\label{prop: moment insufficiency}` (1), `lines 257–260` & Appendix B.2,
  `lines 721–739`): `twoPointStepCoeff`, `twoPointStepHessian`,
  `twoPoint_isProbabilisticallyStable`, `integral_norm_rpow_twoPoint`,
  `exists_probabilisticallyStable_not_isLpStable`.
- Proposition 2 (`\label{prop: no convergence}`, `lines 743–767`):
  `integral_linearizedSGDIterate_sub`, `not_tendsto_integral_convex_dist_of_escape_dir`,
  `exists_init_not_tendsto_integral_convex_dist`, `not_isLpStable_of_escape_dir`.
- Theorem 2, Part 2 (`\label{prop: moment insufficiency}` (2), `lines 261` & `766`):
  `addHaar_setOf_isLpStable_eq_zero`, `volume_setOf_isLpStable_eq_zero`,
  `exists_strictSaddle_volume_isLpStable_zero`.

## Formalization Notes

- Appendix B.2 (`line 723`): the proof states $|1 - \lambda c_0|^p > 1/2$ instead of
  $|1 - \lambda c_0|^p > 2$; formalized and refuted in `errata_half_threshold_counterexample`.
-/

public section

namespace Papers.arxiv_2303_13093

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Topology

/-! ### 1. Two-Point Bernoulli Witness and Theorem 2, Part 1 -/

section TwoPointWitness

/-- Cylinder event `{ω : ℕ → Bool | ∀ k < t, ω k = false}` where no reset has occurred before
time `t`. -/
private def allFalseEvent (t : ℕ) : Set (ℕ → Bool) :=
  {ω | ∀ k ∈ Finset.range t, ω k = false}

private lemma measurableSet_allFalseEvent (t : ℕ) : MeasurableSet (allFalseEvent t) := by
  have h : allFalseEvent t = (Finset.range t : Set ℕ).pi (fun _ ↦ ({false} : Set Bool)) := by
    ext ω
    simp [allFalseEvent]
  rw [h]
  exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ measurableSet_singleton false

private lemma bernoulliProductMeasure_allFalseEvent (t : ℕ) :
    bernoulliProductMeasure (allFalseEvent t) = (1 / 2 : ℝ≥0∞) ^ t := by
  have h : allFalseEvent t = (Finset.range t : Set ℕ).pi (fun _ ↦ ({false} : Set Bool)) := by
    ext ω
    simp [allFalseEvent]
  rw [bernoulliProductMeasure_def, h,
    Measure.infinitePi_pi (μ := fun _ : ℕ ↦ uniformBoolMeasure) (s := Finset.range t)
      fun _ _ ↦ measurableSet_singleton false]
  simp [Finset.prod_const, Finset.card_range]

private lemma bernoulliProductMeasure_real_allFalseEvent (t : ℕ) :
    bernoulliProductMeasure.real (allFalseEvent t) = (1 / 2 : ℝ) ^ t := by
  rw [measureReal_def, bernoulliProductMeasure_allFalseEvent, ENNReal.toReal_pow]
  norm_num

/-- Two-point step Hessian scalar taking value `1 / lam` on `true` (exact reset to `θ_star`) and
`c₀` on `false` (expansion branch). -/
@[expose] noncomputable def twoPointStepCoeff (lam c₀ : ℝ) (b : Bool) : ℝ :=
  if b then 1 / lam else c₀

/-- Definitional expansion of `twoPointStepCoeff`. -/
lemma twoPointStepCoeff_def (lam c₀ : ℝ) (b : Bool) :
    twoPointStepCoeff lam c₀ b = if b then 1 / lam else c₀ := rfl

@[simp, grind =]
lemma twoPointStepCoeff_true (lam c₀ : ℝ) : twoPointStepCoeff lam c₀ true = 1 / lam := rfl

@[simp, grind =]
lemma twoPointStepCoeff_false (lam c₀ : ℝ) : twoPointStepCoeff lam c₀ false = c₀ := rfl

/-- Isotropic two-point random step Hessian `H_hat t ω = twoPointStepCoeff lam c₀ (ω t) • I`
on a normed space `E`. -/
@[expose] noncomputable def twoPointStepHessian (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (lam c₀ : ℝ) (t : ℕ) (ω : ℕ → Bool) : E →L[ℝ] E :=
  twoPointStepCoeff lam c₀ (ω t) • ContinuousLinearMap.id ℝ E

/-- Definitional expansion of `twoPointStepHessian`. -/
lemma twoPointStepHessian_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (lam c₀ : ℝ) (t : ℕ) (ω : ℕ → Bool) :
    twoPointStepHessian E lam c₀ t ω =
      twoPointStepCoeff lam c₀ (ω t) • ContinuousLinearMap.id ℝ E := rfl

@[simp, grind =]
lemma twoPointStepHessian_apply (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (lam c₀ : ℝ) (t : ℕ) (ω : ℕ → Bool) (x : E) :
    twoPointStepHessian E lam c₀ t ω x = twoPointStepCoeff lam c₀ (ω t) • x := rfl

/-- The two-point step Hessians are mutually independent across time steps `t : ℕ`. -/
theorem iIndepFun_twoPointStepHessian (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace (E →L[ℝ] E)] (lam c₀ : ℝ) :
    iIndepFun (twoPointStepHessian E lam c₀) bernoulliProductMeasure := by
  let g : Bool → E →L[ℝ] E := fun b ↦ twoPointStepCoeff lam c₀ b • ContinuousLinearMap.id ℝ E
  have hg : ∀ _ : ℕ, Measurable g := fun _ ↦ Measurable.of_discrete
  exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ uniformBoolMeasure) (X := fun _ ↦ g) hg

private lemma identDistrib_eval_bernoulli {β : Type*} [MeasurableSpace β]
    (g : Bool → β) (hg : Measurable g) (t : ℕ) :
    IdentDistrib (fun ω : ℕ → Bool ↦ g (ω t)) (fun ω : ℕ → Bool ↦ g (ω 0))
      bernoulliProductMeasure bernoulliProductMeasure := by
  have hmp_t : MeasurePreserving (Function.eval t) bernoulliProductMeasure uniformBoolMeasure :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ uniformBoolMeasure) t
  have hmp_0 : MeasurePreserving (Function.eval 0) bernoulliProductMeasure uniformBoolMeasure :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ uniformBoolMeasure) 0
  refine ⟨(hg.comp (measurable_pi_apply t)).aemeasurable,
    (hg.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
  change Measure.map (g ∘ Function.eval t) bernoulliProductMeasure =
    Measure.map (g ∘ Function.eval 0) bernoulliProductMeasure
  rw [← Measure.map_map hg hmp_t.measurable, ← Measure.map_map hg hmp_0.measurable,
    hmp_t.map_eq, hmp_0.map_eq]

/-- All time steps of `twoPointStepHessian` have identical distribution. -/
theorem identDistrib_twoPointStepHessian (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace (E →L[ℝ] E)] (lam c₀ : ℝ) (t : ℕ) :
    IdentDistrib (twoPointStepHessian E lam c₀ t) (twoPointStepHessian E lam c₀ 0)
      bernoulliProductMeasure bernoulliProductMeasure :=
  identDistrib_eval_bernoulli
    (fun b ↦ twoPointStepCoeff lam c₀ b • ContinuousLinearMap.id ℝ E)
    Measurable.of_discrete t

private lemma twoPoint_iterate_sub (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {lam : ℝ} (hlam : lam ≠ 0) (c₀ : ℝ) (θ_star θ₀ : E) (t : ℕ) (ω : ℕ → Bool) :
    linearizedSGDIterate lam (twoPointStepHessian E lam c₀) θ_star θ₀ t ω - θ_star =
      if ∀ k ∈ Finset.range t, ω k = false then
        ((1 - lam * c₀) ^ t) • (θ₀ - θ_star)
      else 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [linearizedSGDIterate_sub_succ, ih]
    cases hωt : ω t
    · have hstep :
          ∀ x : E, (ContinuousLinearMap.id ℝ E - lam • twoPointStepHessian E lam c₀ t ω) x =
            (1 - lam * c₀) • x := by
        intro x
        simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply, twoPointStepHessian_apply,
          hωt, twoPointStepCoeff_false, smul_smul, sub_smul, one_smul]
      rw [hstep]
      by_cases h_prev : ∀ k ∈ Finset.range t, ω k = false
      · have h_all : ∀ k ∈ Finset.range (t + 1), ω k = false := by
          intro k hk
          rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hk) with hlt | rfl
          · exact h_prev k (Finset.mem_range.mpr hlt)
          · exact hωt
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h h_prev)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h h_all)),
          smul_smul, pow_succ']
      · have h_not_all : ¬ ∀ k ∈ Finset.range (t + 1), ω k = false := by
          intro h_all
          exact h_prev fun k hk ↦
            h_all k (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h_prev h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (h_not_all h)),
          smul_zero]
    · have h_not_all : ¬ ∀ k ∈ Finset.range (t + 1), ω k = false := by
        intro h_all
        have htrue := h_all t (Finset.self_mem_range_succ t)
        rw [hωt] at htrue
        cases htrue
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h_not_all h))]
      simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply, twoPointStepHessian_apply,
        hωt, twoPointStepCoeff_true, smul_smul, mul_one_div_cancel hlam, one_smul, sub_self]

private lemma twoPoint_iterate_eq_add_indicator
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {lam : ℝ} (hlam : lam ≠ 0) (c₀ : ℝ) (θ_star θ₀ : E) (t : ℕ) :
    linearizedSGDIterate lam (twoPointStepHessian E lam c₀) θ_star θ₀ t =
      fun ω ↦ θ_star + (allFalseEvent t).indicator
        (fun _ ↦ ((1 - lam * c₀) ^ t) • (θ₀ - θ_star)) ω := by
  ext ω
  rw [← sub_eq_iff_eq_add', twoPoint_iterate_sub E hlam c₀ θ_star θ₀ t ω]
  by_cases hω : ω ∈ allFalseEvent t
  · have hω' : ∀ k ∈ Finset.range t, ω k = false := hω
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hω')), Set.indicator_of_mem hω]
  · have hω' : ¬ ∀ k ∈ Finset.range t, ω k = false := hω
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hω' h)), Set.indicator_of_notMem hω]

private lemma aestronglyMeasurable_twoPoint_iterate
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {lam : ℝ} (hlam : lam ≠ 0) (c₀ : ℝ) (θ_star θ₀ : E) (t : ℕ) :
    AEStronglyMeasurable
      (linearizedSGDIterate lam (twoPointStepHessian E lam c₀) θ_star θ₀ t)
      bernoulliProductMeasure := by
  rw [twoPoint_iterate_eq_add_indicator E hlam c₀ θ_star θ₀ t]
  exact (stronglyMeasurable_const.add
    (stronglyMeasurable_const.indicator
      (measurableSet_allFalseEvent t))).aestronglyMeasurable

private lemma twoPoint_norm_rpow_eq_indicator
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {lam : ℝ} (hlam : lam ≠ 0) (c₀ : ℝ) {p : ℝ} (hp : 0 < p)
    (θ_star θ₀ : E) (t : ℕ) :
    (fun ω ↦
        ‖linearizedSGDIterate lam (twoPointStepHessian E lam c₀) θ_star θ₀ t ω - θ_star‖ ^ p) =
      (allFalseEvent t).indicator
        (fun _ ↦ ‖θ₀ - θ_star‖ ^ p * (|1 - lam * c₀| ^ p) ^ t) := by
  ext ω
  rw [twoPoint_iterate_sub E hlam c₀ θ_star θ₀ t ω]
  by_cases hω : ω ∈ allFalseEvent t
  · have hω' : ∀ k ∈ Finset.range t, ω k = false := hω
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hω')), Set.indicator_of_mem hω,
      norm_smul, Real.norm_eq_abs, abs_pow,
      Real.mul_rpow (pow_nonneg (abs_nonneg _) t) (norm_nonneg _), ← Real.rpow_natCast,
      ← Real.rpow_mul (abs_nonneg _), mul_comm (t : ℝ) p, Real.rpow_mul (abs_nonneg _),
      Real.rpow_natCast, mul_comm]
  · have hω' : ¬ ∀ k ∈ Finset.range t, ω k = false := hω
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hω' h)), Set.indicator_of_notMem hω,
      norm_zero, Real.zero_rpow hp.ne']

private lemma integrable_norm_rpow_twoPoint
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {lam : ℝ} (hlam : lam ≠ 0) (c₀ : ℝ) {p : ℝ} (hp : 0 < p)
    (θ_star θ₀ : E) (t : ℕ) :
    Integrable
      (fun ω ↦
        ‖linearizedSGDIterate lam (twoPointStepHessian E lam c₀) θ_star θ₀ t ω - θ_star‖ ^ p)
      bernoulliProductMeasure := by
  rw [twoPoint_norm_rpow_eq_indicator E hlam c₀ hp θ_star θ₀ t]
  exact (integrable_const _).indicator (measurableSet_allFalseEvent t)

/-- **Probabilistic stability of the two-point witness (Theorem 2, Part 1)**: for every
`lam ≠ 0` and every `c₀ : ℝ`, the two-point linearized SGD process converges to `θ_star` in
probability because `P(θ_t ≠ θ_star) ≤ 2 ^ (-t) → 0`. -/
theorem twoPoint_isProbabilisticallyStable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {lam : ℝ} (hlam : lam ≠ 0) (c₀ : ℝ) (θ_star θ₀ : E) :
    IsProbabilisticallyStable bernoulliProductMeasure
      (linearizedSGDIterate lam (twoPointStepHessian E lam c₀) θ_star θ₀) θ_star := by
  rw [isProbabilisticallyStable_iff]
  intro ε hε
  have hsub : ∀ t,
      {ω | ε ≤ ‖linearizedSGDIterate lam (twoPointStepHessian E lam c₀) θ_star θ₀ t ω - θ_star‖} ⊆
        allFalseEvent t := by
    intro t ω hω
    change ε ≤ ‖linearizedSGDIterate lam (twoPointStepHessian E lam c₀) θ_star θ₀ t ω - θ_star‖
      at hω
    by_contra hnot
    have hnot' : ¬ ∀ k ∈ Finset.range t, ω k = false := hnot
    rw [twoPoint_iterate_sub E hlam c₀ θ_star θ₀ t ω,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot' h)), norm_zero] at hω
    linarith
  have htend_half : Tendsto (fun t : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ t) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_half
    (fun _ ↦ zero_le) (fun t ↦ ?_)
  calc
    bernoulliProductMeasure
        {ω | ε ≤ ‖linearizedSGDIterate lam (twoPointStepHessian E lam c₀) θ_star θ₀ t ω - θ_star‖}
      ≤ bernoulliProductMeasure (allFalseEvent t) := measure_mono (hsub t)
    _ = (1 / 2 : ℝ≥0∞) ^ t := bernoulliProductMeasure_allFalseEvent t

/-- **Exact $p$-th moment formula for the two-point process (Appendix B.2, Eq. (32))**: for
`lam ≠ 0` and `p > 0`,
`𝔼[‖θ_t - θ_star‖^p] = ‖θ₀ - θ_star‖^p * (|1 - lam * c₀|^p / 2)^t`. -/
theorem integral_norm_rpow_twoPoint (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {lam : ℝ} (hlam : lam ≠ 0) (c₀ : ℝ) {p : ℝ} (hp : 0 < p) (θ_star θ₀ : E) (t : ℕ) :
    (∫ ω, ‖linearizedSGDIterate lam (twoPointStepHessian E lam c₀) θ_star θ₀ t ω - θ_star‖ ^ p
      ∂bernoulliProductMeasure) =
      ‖θ₀ - θ_star‖ ^ p * ((|1 - lam * c₀| ^ p) / 2) ^ t := by
  rw [twoPoint_norm_rpow_eq_indicator E hlam c₀ hp θ_star θ₀ t,
    integral_indicator_const _ (measurableSet_allFalseEvent t),
    bernoulliProductMeasure_real_allFalseEvent, smul_eq_mul]
  ring

/-- **Theorem 2, Part 1 (`\label{prop: moment insufficiency}` (1), lines 257–260 & Appendix B.2,
lines 721–739)**: for every nontrivial normed space `E`, every stationary point `θ_star : E`,
every learning rate `lam > 0`, and every moment order `p > 0`, there exist a probability space
`(Ω, P)`, i.i.d. step Hessians `H_hat`, and an initialization `θ₀` such that linearized SGD is
probabilistically stable at `θ_star` yet fails to be $L_p$-stable. -/
theorem exists_probabilisticallyStable_not_isLpStable (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] [MeasurableSpace (E →L[ℝ] E)]
    (θ_star : E) {lam : ℝ} (hlam : 0 < lam) {p : ℝ} (hp : 0 < p) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (H_hat : ℕ → Ω → E →L[ℝ] E) (θ₀ : E),
      iIndepFun H_hat P ∧
      (∀ t, IdentDistrib (H_hat t) (H_hat 0) P P) ∧
      IsProbabilisticallyStable P (linearizedSGDIterate lam H_hat θ_star θ₀) θ_star ∧
      ¬ IsLpStable P p (linearizedSGDIterate lam H_hat θ_star θ₀) θ_star := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let c₀ : ℝ := (1 + (3 : ℝ) ^ (1 / p)) / lam
  let θ₀ : E := θ_star + v
  refine ⟨ℕ → Bool, inferInstance, bernoulliProductMeasure, inferInstance,
    twoPointStepHessian E lam c₀, θ₀,
    iIndepFun_twoPointStepHessian E lam c₀,
    identDistrib_twoPointStepHessian E lam c₀,
    twoPoint_isProbabilisticallyStable E hlam.ne' c₀ θ_star θ₀, ?_⟩
  rw [isLpStable_iff_bochner hp (aestronglyMeasurable_twoPoint_iterate E hlam.ne' c₀ θ_star θ₀)]
  have h1lc : 1 - lam * c₀ = -(3 : ℝ) ^ (1 / p) := by
    simp only [c₀]
    rw [mul_div_cancel₀ _ hlam.ne']
    ring
  have habs_p : |1 - lam * c₀| ^ p = 3 := by
    rw [h1lc, abs_neg, abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _),
      ← Real.rpow_mul (by norm_num), one_div_mul_cancel hp.ne', Real.rpow_one]
  have hnorm_pos : 0 < ‖θ₀ - θ_star‖ ^ p := by
    have : ‖θ₀ - θ_star‖ = ‖v‖ := by simp [θ₀]
    rw [this]
    exact Real.rpow_pos_of_pos (norm_pos_iff.mpr hv) p
  rintro ⟨_, hLp⟩
  have hge : ∀ t : ℕ, ‖θ₀ - θ_star‖ ^ p ≤
      ∫ ω, ‖linearizedSGDIterate lam (twoPointStepHessian E lam c₀) θ_star θ₀ t ω - θ_star‖ ^ p
        ∂bernoulliProductMeasure := by
    intro t
    rw [integral_norm_rpow_twoPoint E hlam.ne' c₀ hp θ_star θ₀ t, habs_p]
    have hpow : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
    nlinarith
  have hle0 : ‖θ₀ - θ_star‖ ^ p ≤ 0 := ge_of_tendsto' hLp hge
  linarith

/-- **Erratum counterexample (`version5_arxiv.tex`, Appendix B.2, line 723)**: the source proof
states $|1 - \lambda c_0|^p > 1/2$ instead of $|1 - \lambda c_0|^p > 2$. For $\lambda = 1$,
$p = 1$, and $c_0 = 0$, we have $|1 - \lambda c_0|^1 = 1 > 1/2$, yet the two-point process
has $\mathbb{E}[\|\theta_t - \theta^*\|^1] = \|\theta_0 - \theta^*\| (1/2)^t \to 0$, so `IsLpStable`
actually holds for every initial condition. -/
theorem errata_half_threshold_counterexample (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (θ_star θ₀ : E) :
    (1 / 2 : ℝ) < |1 - (1 : ℝ) * 0| ^ (1 : ℝ) ∧
      IsLpStable bernoulliProductMeasure 1
        (linearizedSGDIterate 1 (twoPointStepHessian E 1 0) θ_star θ₀) θ_star := by
  refine ⟨by norm_num, ?_⟩
  rw [isLpStable_iff_bochner zero_lt_one
    (aestronglyMeasurable_twoPoint_iterate E one_ne_zero 0 θ_star θ₀)]
  refine ⟨Eventually.of_forall
    (integrable_norm_rpow_twoPoint E one_ne_zero 0 zero_lt_one θ_star θ₀), ?_⟩
  have heq :
      (fun t : ℕ ↦ ∫ ω,
          ‖linearizedSGDIterate 1 (twoPointStepHessian E 1 0) θ_star θ₀ t ω - θ_star‖ ^ (1 : ℝ)
            ∂bernoulliProductMeasure) =
        fun t : ℕ ↦ ‖θ₀ - θ_star‖ * (1 / 2 : ℝ) ^ t := by
    ext t
    rw [integral_norm_rpow_twoPoint E one_ne_zero 0 zero_lt_one θ_star θ₀ t]
    norm_num
  rw [heq]
  have hhalf : Tendsto (fun t : ℕ ↦ (1 / 2 : ℝ) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using tendsto_const_nhds.mul hhalf

end TwoPointWitness

/-! ### 2. Expected Iterate Trajectory and Escape-Direction Instability (Proposition 2) -/

section EscapeDirectionInstability

private def stepFinsetMap (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (lam : ℝ) (θ_star θ₀ : E) : (t : ℕ) → (Finset.range t → (E →L[ℝ] E)) → E
  | 0, _ => θ₀ - θ_star
  | t + 1, y =>
      (ContinuousLinearMap.id ℝ E - lam • y ⟨t, Finset.self_mem_range_succ t⟩)
        (stepFinsetMap E lam θ_star θ₀ t
          (fun j : Finset.range t ↦
            y ⟨j.1, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp j.2))⟩))

private lemma measurable_stepFinsetMap (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)]
    (lam : ℝ) (θ_star θ₀ : E) (t : ℕ) :
    Measurable (stepFinsetMap E lam θ_star θ₀ t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have happly : Continuous (fun p : (E →L[ℝ] E) × E ↦ p.1 p.2) :=
      ((ContinuousLinearMap.id ℝ (E →L[ℝ] E)).flip.isBoundedBilinearMap.continuous).comp
        (continuous_snd.prodMk continuous_fst)
    have hsub : Continuous (fun A : E →L[ℝ] E ↦ ContinuousLinearMap.id ℝ E - lam • A) :=
      continuous_const.sub (continuous_id.const_smul lam)
    have hop :
        Measurable (fun y : Finset.range (t + 1) → (E →L[ℝ] E) ↦
          ContinuousLinearMap.id ℝ E - lam • y ⟨t, Finset.self_mem_range_succ t⟩) :=
      hsub.measurable.comp (measurable_pi_apply _)
    have hprev :
        Measurable (fun y : Finset.range (t + 1) → (E →L[ℝ] E) ↦
          stepFinsetMap E lam θ_star θ₀ t
            (fun j : Finset.range t ↦
              y ⟨j.1, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp j.2))⟩)) :=
      ih.comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _)
    exact happly.measurable.comp (hop.prodMk hprev)

private lemma linearizedSGDIterate_sub_eq_stepFinsetMap {Ω E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (lam : ℝ) (H_hat : ℕ → Ω → E →L[ℝ] E) (θ_star θ₀ : E) (t : ℕ) (ω : Ω) :
    linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star =
      stepFinsetMap E lam θ_star θ₀ t (fun j : Finset.range t ↦ H_hat j.1 ω) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [linearizedSGDIterate_sub_succ, ih]
    rfl

private lemma indepFun_step_linearizedSGDIterate_sub {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)]
    {H_hat : ℕ → Ω → E →L[ℝ] E} (hindep : iIndepFun H_hat P) (hmeas : ∀ t, Measurable (H_hat t))
    (lam : ℝ) (θ_star θ₀ : E) (t : ℕ) :
    IndepFun (H_hat t) (fun ω ↦ linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star) P := by
  have hdisj : Disjoint ({t} : Finset ℕ) (Finset.range t) :=
    Finset.disjoint_singleton_left.mpr Finset.notMem_range_self
  have hfin := hindep.indepFun_finset ({t} : Finset ℕ) (Finset.range t) hdisj hmeas
  have hleft :
      Measurable (fun x : ({t} : Finset ℕ) → (E →L[ℝ] E) ↦ x ⟨t, Finset.mem_singleton_self t⟩) :=
    measurable_pi_apply _
  have hcomp := hfin.comp hleft (measurable_stepFinsetMap E lam θ_star θ₀ t)
  have h_eq :
      (fun ω ↦ linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star) =
        stepFinsetMap E lam θ_star θ₀ t ∘ (fun ω (j : Finset.range t) ↦ H_hat j.1 ω) := by
    ext ω
    exact linearizedSGDIterate_sub_eq_stepFinsetMap lam H_hat θ_star θ₀ t ω
  rw [h_eq]
  exact hcomp

private lemma integrable_linearizedSGDIterate_sub {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)]
    {H_hat : ℕ → Ω → E →L[ℝ] E} (hindep : iIndepFun H_hat P) (hmeas : ∀ t, Measurable (H_hat t))
    (hint : ∀ t, Integrable (H_hat t) P) (lam : ℝ) (θ_star θ₀ : E) (t : ℕ) :
    Integrable (fun ω ↦ linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star) P := by
  induction t with
  | zero =>
    simp [linearizedSGDIterate_zero]
  | succ t ih =>
    have hind := indepFun_step_linearizedSGDIterate_sub hindep hmeas lam θ_star θ₀ t
    let B : E →L[ℝ] (E →L[ℝ] E) →L[ℝ] E := (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).flip
    have happly_int :
        Integrable (fun ω ↦ H_hat t ω (linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star)) P :=
      hind.symm.integrable_bilin ih (hint t) B
    have hstep_eq :
        (fun ω ↦ linearizedSGDIterate lam H_hat θ_star θ₀ (t + 1) ω - θ_star) =
          fun ω ↦ (linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star) -
            lam • H_hat t ω (linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star) := by
      ext ω
      simp only [linearizedSGDIterate_sub_succ, sub_apply,
        ContinuousLinearMap.id_apply, smul_apply]
    rw [hstep_eq]
    exact ih.sub (happly_int.smul lam)

/-- **Expected linearized SGD trajectory (Proposition 2, Eq. (33))**: for independent step
Hessians `H_hat` with common expectation `H`,
`𝔼[θ_t - θ_star] = (I - λ H)^t (θ₀ - θ_star)`. -/
theorem integral_linearizedSGDIterate_sub {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {mCLM : MeasurableSpace (E →L[ℝ] E)} {hbCLM : BorelSpace (E →L[ℝ] E)}
    {H_hat : ℕ → Ω → E →L[ℝ] E} {H : E →L[ℝ] E}
    (hindep : iIndepFun H_hat P) (hmeas : ∀ t, Measurable (H_hat t))
    (hint : ∀ t, Integrable (H_hat t) P) (hmean : ∀ t, ∫ ω, H_hat t ω ∂P = H)
    (lam : ℝ) (θ_star θ₀ : E) (t : ℕ) :
    (∫ ω, (linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star) ∂P) =
      ((ContinuousLinearMap.id ℝ E - lam • H) ^ t) (θ₀ - θ_star) := by
  have : BorelSpace (E →L[ℝ] E) := hbCLM
  induction t with
  | zero =>
    simp [integral_const]
  | succ t ih =>
    have hZ_int := integrable_linearizedSGDIterate_sub hindep hmeas hint lam θ_star θ₀ t
    have hind := indepFun_step_linearizedSGDIterate_sub hindep hmeas lam θ_star θ₀ t
    let B : E →L[ℝ] (E →L[ℝ] E) →L[ℝ] E := (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).flip
    have happly_int :
        Integrable (fun ω ↦ H_hat t ω (linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star)) P :=
      hind.symm.integrable_bilin hZ_int (hint t) B
    have hbilin :
        (∫ ω, H_hat t ω (linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star) ∂P) =
          H (∫ ω, (linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star) ∂P) := by
      have h := hind.symm.integral_bilin hZ_int (hint t) B
      simpa [B, hmean t] using h
    have hstep_eq :
        (fun ω ↦ linearizedSGDIterate lam H_hat θ_star θ₀ (t + 1) ω - θ_star) =
          fun ω ↦ (linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star) -
            lam • H_hat t ω (linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star) := by
      ext ω
      simp only [linearizedSGDIterate_sub_succ, sub_apply,
        ContinuousLinearMap.id_apply, smul_apply]
    have hsmul_int :
        Integrable
          (fun ω ↦ lam • H_hat t ω (linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star)) P :=
      happly_int.smul lam
    rw [hstep_eq, integral_sub hZ_int hsmul_int,
      integral_smul, hbilin, ih, pow_succ', mul_apply_eq_comp, sub_apply,
      ContinuousLinearMap.id_apply, smul_apply]

/-- Uncentered expected trajectory `𝔼[θ_t] = θ_star + (I - λ H)^t (θ₀ - θ_star)`. -/
theorem integral_linearizedSGDIterate {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {mCLM : MeasurableSpace (E →L[ℝ] E)} {hbCLM : BorelSpace (E →L[ℝ] E)}
    {H_hat : ℕ → Ω → E →L[ℝ] E} {H : E →L[ℝ] E}
    (hindep : iIndepFun H_hat P) (hmeas : ∀ t, Measurable (H_hat t))
    (hint : ∀ t, Integrable (H_hat t) P) (hmean : ∀ t, ∫ ω, H_hat t ω ∂P = H)
    (lam : ℝ) (θ_star θ₀ : E) (t : ℕ) :
    (∫ ω, linearizedSGDIterate lam H_hat θ_star θ₀ t ω ∂P) =
      θ_star + ((ContinuousLinearMap.id ℝ E - lam • H) ^ t) (θ₀ - θ_star) := by
  have : BorelSpace (E →L[ℝ] E) := hbCLM
  have hZ_int := integrable_linearizedSGDIterate_sub hindep hmeas hint lam θ_star θ₀ t
  have h_eq :
      (fun ω ↦ linearizedSGDIterate lam H_hat θ_star θ₀ t ω) =
        fun ω ↦ (linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star) + θ_star := by
    ext ω
    abel
  rw [h_eq, integral_add hZ_int (integrable_const θ_star), integral_const, probReal_univ,
    one_smul, integral_linearizedSGDIterate_sub (hbCLM := hbCLM) hindep hmeas hint hmean
      lam θ_star θ₀ t, add_comm]

private lemma inner_pow_one_sub_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : E →L[ℝ] E} (hsym : ∀ u w, ⟪H u, w⟫_ℝ = ⟪u, H w⟫_ℝ)
    {v : E} {μ : ℝ} (hv : H v = μ • v) (lam : ℝ) (t : ℕ) (w : E) :
    ⟪v, ((ContinuousLinearMap.id ℝ E - lam • H) ^ t) w⟫_ℝ =
      (1 - lam * μ) ^ t * ⟪v, w⟫_ℝ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', mul_apply_eq_comp, sub_apply,
      ContinuousLinearMap.id_apply, smul_apply, inner_sub_right,
      inner_smul_right, ← hsym, hv, inner_smul_left, RCLike.conj_to_real, ih]
    ring

private lemma tendsto_norm_integral_linearizedSGDIterate_sub_atTop {Ω E : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {mCLM : MeasurableSpace (E →L[ℝ] E)} {hbCLM : BorelSpace (E →L[ℝ] E)}
    {H_hat : ℕ → Ω → E →L[ℝ] E} {H : E →L[ℝ] E}
    (hindep : iIndepFun H_hat P) (hmeas : ∀ t, Measurable (H_hat t))
    (hint : ∀ t, Integrable (H_hat t) P) (hmean : ∀ t, ∫ ω, H_hat t ω ∂P = H)
    (hsym : ∀ u w, ⟪H u, w⟫_ℝ = ⟪u, H w⟫_ℝ)
    {v : E} (hv_ne : v ≠ 0) {μ : ℝ} (hv : H v = μ • v) (hμ : μ < 0)
    {lam : ℝ} (hlam : 0 < lam) {θ_star θ₀ : E} (hoverlap : ⟪v, θ₀ - θ_star⟫_ℝ ≠ 0) :
    Tendsto (fun t ↦ ‖∫ ω, (linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star) ∂P‖)
      atTop atTop := by
  have : BorelSpace (E →L[ℝ] E) := hbCLM
  have h1_lt : 1 < 1 - lam * μ := by nlinarith
  have h1_nonneg : 0 ≤ 1 - lam * μ := zero_le_one.trans h1_lt.le
  have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hc_pos : 0 < |⟪v, θ₀ - θ_star⟫_ℝ| / ‖v‖ := div_pos (abs_pos.mpr hoverlap) hv_norm
  have hlower : ∀ t : ℕ,
      (1 - lam * μ) ^ t * (|⟪v, θ₀ - θ_star⟫_ℝ| / ‖v‖) ≤
        ‖∫ ω, (linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star) ∂P‖ := by
    intro t
    rw [mul_div_assoc', div_le_iff₀' hv_norm,
      integral_linearizedSGDIterate_sub (hbCLM := hbCLM) hindep hmeas hint hmean lam θ_star θ₀ t]
    have hinner := inner_pow_one_sub_smul hsym hv lam t (θ₀ - θ_star)
    have hcs := abs_real_inner_le_norm v
      (((ContinuousLinearMap.id ℝ E - lam • H) ^ t) (θ₀ - θ_star))
    rw [hinner, abs_mul, abs_pow, abs_of_nonneg h1_nonneg] at hcs
    exact hcs
  have htend_mul :
      Tendsto (fun t : ℕ ↦ (1 - lam * μ) ^ t * (|⟪v, θ₀ - θ_star⟫_ℝ| / ‖v‖)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt h1_lt).atTop_mul_const hc_pos
  exact tendsto_atTop_mono hlower htend_mul

private lemma aestronglyMeasurable_linearizedSGDIterate {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)]
    {H_hat : ℕ → Ω → E →L[ℝ] E} (hmeas : ∀ t, Measurable (H_hat t))
    (lam : ℝ) (θ_star θ₀ : E) (t : ℕ) :
    AEStronglyMeasurable (linearizedSGDIterate lam H_hat θ_star θ₀ t) P := by
  have hsub : Measurable (fun ω ↦ linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star) := by
    have h_eq :
        (fun ω ↦ linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star) =
          stepFinsetMap E lam θ_star θ₀ t ∘ (fun ω (j : Finset.range t) ↦ H_hat j.1 ω) := by
      ext ω
      exact linearizedSGDIterate_sub_eq_stepFinsetMap lam H_hat θ_star θ₀ t ω
    rw [h_eq]
    exact (measurable_stepFinsetMap E lam θ_star θ₀ t).comp
      (measurable_pi_iff.mpr fun j ↦ hmeas j.1)
  have h_add :
      linearizedSGDIterate lam H_hat θ_star θ₀ t =
        fun ω ↦ (linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star) + θ_star := by
    ext ω
    abel
  rw [h_add]
  exact (hsub.add_const θ_star).aestronglyMeasurable

private lemma not_tendsto_integral_convex_dist_aux {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {mCLM : MeasurableSpace (E →L[ℝ] E)} {hbCLM : BorelSpace (E →L[ℝ] E)}
    {H_hat : ℕ → Ω → E →L[ℝ] E} {H : E →L[ℝ] E}
    (hindep : iIndepFun H_hat P) (hmeas : ∀ t, Measurable (H_hat t))
    (hint : ∀ t, Integrable (H_hat t) P) (hmean : ∀ t, ∫ ω, H_hat t ω ∂P = H)
    (hsym : ∀ u w, ⟪H u, w⟫_ℝ = ⟪u, H w⟫_ℝ)
    {v : E} (hv_ne : v ≠ 0) {μ : ℝ} (hv : H v = μ • v) (hμ : μ < 0)
    {lam : ℝ} (hlam : 0 < lam) {θ_star θ₀ : E} (hoverlap : ⟪v, θ₀ - θ_star⟫_ℝ ≠ 0)
    {f : E → ℝ} (hf_conv : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f)
    (hf_int : ∀ᶠ t in atTop,
      Integrable (fun ω ↦ f (linearizedSGDIterate lam H_hat θ_star θ₀ t ω)) P)
    (hcoercive : ∃ R δ : ℝ, 0 < δ ∧ ∀ x : E, R ≤ ‖x - θ_star‖ → δ ≤ f x) :
    ¬ Tendsto (fun t ↦ ∫ ω, f (linearizedSGDIterate lam H_hat θ_star θ₀ t ω) ∂P) atTop (𝓝 0) := by
  have : BorelSpace (E →L[ℝ] E) := hbCLM
  rcases hcoercive with ⟨R, δ, hδ, hR⟩
  have hθ_int : ∀ t, Integrable (linearizedSGDIterate lam H_hat θ_star θ₀ t) P := by
    intro t
    have hZ := integrable_linearizedSGDIterate_sub hindep hmeas hint lam θ_star θ₀ t
    exact (hZ.add (integrable_const θ_star)).congr
      (Eventually.of_forall fun ω ↦ sub_add_cancel _ _)
  have htend_norm :
      Tendsto (fun t ↦ ‖∫ ω, (linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star) ∂P‖)
        atTop atTop :=
    tendsto_norm_integral_linearizedSGDIterate_sub_atTop (hbCLM := hbCLM) hindep hmeas hint hmean
      hsym hv_ne hv hμ hlam hoverlap
  have hge_R :
      ∀ᶠ t in atTop, R ≤ ‖∫ ω, (linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star) ∂P‖ :=
    tendsto_atTop.mp htend_norm R
  have hge_δ :
      ∀ᶠ t in atTop, δ ≤ ∫ ω, f (linearizedSGDIterate lam H_hat θ_star θ₀ t ω) ∂P := by
    filter_upwards [hf_int, hge_R] with t ht_int ht_R
    have hjensen := hf_conv.map_integral_le hf_cont.continuousOn isClosed_univ
      (Eventually.of_forall fun _ ↦ Set.mem_univ _) (hθ_int t) ht_int
    have hsub_eq :
        (∫ ω, linearizedSGDIterate lam H_hat θ_star θ₀ t ω ∂P) - θ_star =
          ∫ ω, (linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star) ∂P := by
      rw [integral_linearizedSGDIterate (hbCLM := hbCLM) hindep hmeas hint hmean lam θ_star θ₀ t,
        integral_linearizedSGDIterate_sub (hbCLM := hbCLM) hindep hmeas hint hmean lam θ_star θ₀ t]
      abel
    have hR' : R ≤ ‖(∫ ω, linearizedSGDIterate lam H_hat θ_star θ₀ t ω ∂P) - θ_star‖ := by
      rwa [hsub_eq]
    exact (hR _ hR').trans hjensen
  intro htend0
  have hle0 : δ ≤ 0 := ge_of_tendsto htend0 hge_δ
  linarith

/-- **Proposition 2 (`\label{prop: no convergence}`, general convex distance form, lines 743–765)**:
around a strict saddle where the expected Hessian `H` has an eigenvector `v ≠ 0` with negative
eigenvalue `μ < 0`, for any `lam > 0`, any initialization `θ₀` overlapping with `v`
(`⟪v, θ₀ - θ_star⟫_ℝ ≠ 0`), and any continuous convex function `f : E → ℝ` bounded below by
`c * ‖x - θ_star‖` with `c > 0`, the expected distance `𝔼[f(θ_t)]` does not converge to `0`. -/
theorem not_tendsto_integral_convex_dist_of_escape_dir {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {mCLM : MeasurableSpace (E →L[ℝ] E)} {hbCLM : BorelSpace (E →L[ℝ] E)}
    {H_hat : ℕ → Ω → E →L[ℝ] E} {H : E →L[ℝ] E}
    (hindep : iIndepFun H_hat P) (hmeas : ∀ t, Measurable (H_hat t))
    (hint : ∀ t, Integrable (H_hat t) P) (hmean : ∀ t, ∫ ω, H_hat t ω ∂P = H)
    (hsym : ∀ u w, ⟪H u, w⟫_ℝ = ⟪u, H w⟫_ℝ)
    {v : E} (hv_ne : v ≠ 0) {μ : ℝ} (hv : H v = μ • v) (hμ : μ < 0)
    {lam : ℝ} (hlam : 0 < lam) {θ_star θ₀ : E} (hoverlap : ⟪v, θ₀ - θ_star⟫_ℝ ≠ 0)
    {f : E → ℝ} (hf_conv : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f)
    (hf_int : ∀ t, Integrable (fun ω ↦ f (linearizedSGDIterate lam H_hat θ_star θ₀ t ω)) P)
    {c : ℝ} (hc : 0 < c) (hcoercive : ∀ x : E, c * ‖x - θ_star‖ ≤ f x) :
    ¬ Tendsto (fun t ↦ ∫ ω, f (linearizedSGDIterate lam H_hat θ_star θ₀ t ω) ∂P) atTop (𝓝 0) := by
  have hcoercive' : ∃ R δ : ℝ, 0 < δ ∧ ∀ x : E, R ≤ ‖x - θ_star‖ → δ ≤ f x := by
    refine ⟨1 / c, 1, zero_lt_one, fun x hx ↦ ?_⟩
    have h1 : (1 : ℝ) ≤ c * ‖x - θ_star‖ := by
      calc
        (1 : ℝ) = c * (1 / c) := (mul_one_div_cancel hc.ne').symm
        _ ≤ c * ‖x - θ_star‖ := mul_le_mul_of_nonneg_left hx hc.le
    exact h1.trans (hcoercive x)
  exact not_tendsto_integral_convex_dist_aux (hbCLM := hbCLM) hindep hmeas hint hmean hsym
    hv_ne hv hμ hlam hoverlap hf_conv hf_cont (Eventually.of_forall hf_int) hcoercive'

/-- **Proposition 2 (`\label{prop: no convergence}`, existential-first quantifier order)**:
for every strict saddle point `θ_star`, there exists an initialization `θ₀` (namely `θ_star + v`
along an escape eigenvector `v`) such that for every learning rate `lam > 0` and every continuous
convex coercive distance `f : E → ℝ` (covering `‖x - θ_star‖ ^ p` for all `p ≥ 1` as well as
linear-coercive distances), `𝔼[f(θ_t)]` fails to converge to `0`. -/
theorem exists_init_not_tendsto_integral_convex_dist {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {mCLM : MeasurableSpace (E →L[ℝ] E)} {hbCLM : BorelSpace (E →L[ℝ] E)}
    {H_hat : ℕ → Ω → E →L[ℝ] E} {H : E →L[ℝ] E}
    (hindep : iIndepFun H_hat P) (hmeas : ∀ t, Measurable (H_hat t))
    (hint : ∀ t, Integrable (H_hat t) P) (hmean : ∀ t, ∫ ω, H_hat t ω ∂P = H)
    (hsym : ∀ u w, ⟪H u, w⟫_ℝ = ⟪u, H w⟫_ℝ)
    {v : E} (hv_ne : v ≠ 0) {μ : ℝ} (hv : H v = μ • v) (hμ : μ < 0)
    (θ_star : E) :
    ∃ θ₀ : E, ∀ (lam : ℝ), 0 < lam → ∀ (f : E → ℝ),
      ConvexOn ℝ Set.univ f → Continuous f →
      (∀ᶠ t in atTop,
        Integrable (fun ω ↦ f (linearizedSGDIterate lam H_hat θ_star θ₀ t ω)) P) →
      (∃ R δ : ℝ, 0 < δ ∧ ∀ x : E, R ≤ ‖x - θ_star‖ → δ ≤ f x) →
      ¬ Tendsto (fun t ↦ ∫ ω, f (linearizedSGDIterate lam H_hat θ_star θ₀ t ω) ∂P)
        atTop (𝓝 0) := by
  refine ⟨θ_star + v, fun lam hlam f hf_conv hf_cont hf_int hcoercive ↦ ?_⟩
  have hoverlap : ⟪v, (θ_star + v) - θ_star⟫_ℝ ≠ 0 := by
    rw [add_sub_cancel_left]
    exact inner_self_ne_zero.mpr hv_ne
  exact not_tendsto_integral_convex_dist_aux (hbCLM := hbCLM) hindep hmeas hint hmean hsym
    hv_ne hv hμ hlam hoverlap hf_conv hf_cont hf_int hcoercive

private lemma convexOn_norm_sub_rpow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (θ_star : E) {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (fun x : E ↦ ‖x - θ_star‖ ^ p) := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hrpow_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun r : ℝ ↦ r ^ p) := convexOn_rpow hp
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have htri : ‖(a • x + b • y) - θ_star‖ ≤ a * ‖x - θ_star‖ + b * ‖y - θ_star‖ := by
    have hsplit : (a • x + b • y) - θ_star = a • (x - θ_star) + b • (y - θ_star) := by
      rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
    rw [hsplit]
    exact (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb])
  have hmono : ‖(a • x + b • y) - θ_star‖ ^ p ≤ (a * ‖x - θ_star‖ + b * ‖y - θ_star‖) ^ p :=
    Real.rpow_le_rpow (norm_nonneg _) htri hp0
  exact hmono.trans (hrpow_conv.2 (Set.mem_Ici.mpr (norm_nonneg _))
    (Set.mem_Ici.mpr (norm_nonneg _)) ha hb hab)

/-- **Proposition 2 ($L_p$ instability along strict saddle escape directions, `p ≥ 1`)**:
whenever `H` has a negative eigenvalue `μ < 0` with eigenvector `v ≠ 0`, `lam > 0`, `1 ≤ p`, and
`⟪v, θ₀ - θ_star⟫_ℝ ≠ 0`, linearized SGD is not $L_p$-stable at `θ_star`. -/
theorem not_isLpStable_of_escape_dir {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {mCLM : MeasurableSpace (E →L[ℝ] E)} {hbCLM : BorelSpace (E →L[ℝ] E)}
    {H_hat : ℕ → Ω → E →L[ℝ] E} {H : E →L[ℝ] E}
    (hindep : iIndepFun H_hat P) (hmeas : ∀ t, Measurable (H_hat t))
    (hint : ∀ t, Integrable (H_hat t) P) (hmean : ∀ t, ∫ ω, H_hat t ω ∂P = H)
    (hsym : ∀ u w, ⟪H u, w⟫_ℝ = ⟪u, H w⟫_ℝ)
    {v : E} (hv_ne : v ≠ 0) {μ : ℝ} (hv : H v = μ • v) (hμ : μ < 0)
    {lam : ℝ} (hlam : 0 < lam) {p : ℝ} (hp : 1 ≤ p)
    {θ_star θ₀ : E} (hoverlap : ⟪v, θ₀ - θ_star⟫_ℝ ≠ 0) :
    ¬ IsLpStable P p (linearizedSGDIterate lam H_hat θ_star θ₀) θ_star := by
  have : BorelSpace (E →L[ℝ] E) := hbCLM
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  intro hLp
  rw [isLpStable_iff_bochner hp_pos
    (aestronglyMeasurable_linearizedSGDIterate P hmeas lam θ_star θ₀)] at hLp
  rcases hLp with ⟨hint_p, htend0⟩
  have hcoercive : ∃ R δ : ℝ, 0 < δ ∧ ∀ x : E, R ≤ ‖x - θ_star‖ → δ ≤ ‖x - θ_star‖ ^ p :=
    ⟨1, 1, zero_lt_one, fun x hx ↦ Real.one_le_rpow hx hp0⟩
  exact not_tendsto_integral_convex_dist_aux (hbCLM := hbCLM) hindep hmeas hint hmean hsym
    hv_ne hv hμ hlam hoverlap (convexOn_norm_sub_rpow θ_star hp)
    (((continuous_id.sub continuous_const).norm).rpow_const (fun _ ↦ Or.inr hp0))
    hint_p hcoercive htend0

end EscapeDirectionInstability

/-! ### 3. Lebesgue Measure Zero of $L_p$-Stable Initializations (Theorem 2, Part 2) -/

section MeasureZeroStability

/-- **Theorem 2, Part 2 (`\label{prop: moment insufficiency}` (2), lines 261 & 766, general Haar
measure form)**: on any finite-dimensional real inner product space `E` equipped with an additive
Haar measure `vol`, around any strict saddle (`H` symmetric with an eigenvector `v ≠ 0` and
eigenvalue `μ < 0`), for any `lam > 0` and `p ≥ 1`, the set of initializations `θ₀` for which
linearized SGD is $L_p$-stable has `vol`-measure zero. -/
theorem addHaar_setOf_isLpStable_eq_zero {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {mCLM : MeasurableSpace (E →L[ℝ] E)} {hbCLM : BorelSpace (E →L[ℝ] E)}
    (vol : Measure E) [Measure.IsAddHaarMeasure vol]
    {H_hat : ℕ → Ω → E →L[ℝ] E} {H : E →L[ℝ] E}
    (hindep : iIndepFun H_hat P) (hmeas : ∀ t, Measurable (H_hat t))
    (hint : ∀ t, Integrable (H_hat t) P) (hmean : ∀ t, ∫ ω, H_hat t ω ∂P = H)
    (hsym : ∀ u w, ⟪H u, w⟫_ℝ = ⟪u, H w⟫_ℝ)
    {v : E} (hv_ne : v ≠ 0) {μ : ℝ} (hv : H v = μ • v) (hμ : μ < 0)
    {lam : ℝ} (hlam : 0 < lam) {p : ℝ} (hp : 1 ≤ p) (θ_star : E) :
    vol {θ₀ : E | IsLpStable P p (linearizedSGDIterate lam H_hat θ_star θ₀) θ_star} = 0 := by
  have : BorelSpace (E →L[ℝ] E) := hbCLM
  let H_perp : AffineSubspace ℝ E := AffineSubspace.mk' θ_star (Submodule.span ℝ {v})ᗮ
  have hsub :
      {θ₀ : E | IsLpStable P p (linearizedSGDIterate lam H_hat θ_star θ₀) θ_star} ⊆
        (H_perp : Set E) := by
    intro θ₀ hLp
    have horth : ⟪v, θ₀ - θ_star⟫_ℝ = 0 := by
      by_contra hoverlap
      exact not_isLpStable_of_escape_dir (hbCLM := hbCLM) hindep hmeas hint hmean hsym
        hv_ne hv hμ hlam hp hoverlap hLp
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
      Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact horth
  have hne_top : H_perp ≠ ⊤ := by
    intro htop
    have hdir : (Submodule.span ℝ {v})ᗮ = ⊤ := by
      have h1 : H_perp.direction = (Submodule.span ℝ {v})ᗮ :=
        AffineSubspace.direction_mk' θ_star _
      rw [htop, AffineSubspace.direction_top] at h1
      exact h1.symm
    have hv_mem : v ∈ (Submodule.span ℝ {v})ᗮ := by
      rw [hdir]
      trivial
    have hv_inner : ⟪v, v⟫_ℝ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv_mem
    exact hv_ne (inner_self_eq_zero.mp hv_inner)
  exact measure_mono_null hsub (Measure.addHaar_affineSubspace vol H_perp hne_top)

/-- **Theorem 2, Part 2 (`\label{prop: moment insufficiency}` (2), Lebesgue `volume` form)**:
for `E = EuclideanSpace ℝ (Fin d)` (or any finite-dimensional real inner product space equipped
with Lebesgue `volume`), the set of $L_p$-stable initializations around a strict saddle has
`volume` zero for every `p ≥ 1`. -/
theorem volume_setOf_isLpStable_eq_zero {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (MeasureTheory.volume : Measure E)]
    {mCLM : MeasurableSpace (E →L[ℝ] E)} {hbCLM : BorelSpace (E →L[ℝ] E)}
    {H_hat : ℕ → Ω → E →L[ℝ] E} {H : E →L[ℝ] E}
    (hindep : iIndepFun H_hat P) (hmeas : ∀ t, Measurable (H_hat t))
    (hint : ∀ t, Integrable (H_hat t) P) (hmean : ∀ t, ∫ ω, H_hat t ω ∂P = H)
    (hsym : ∀ u w, ⟪H u, w⟫_ℝ = ⟪u, H w⟫_ℝ)
    {v : E} (hv_ne : v ≠ 0) {μ : ℝ} (hv : H v = μ • v) (hμ : μ < 0)
    {lam : ℝ} (hlam : 0 < lam) {p : ℝ} (hp : 1 ≤ p) (θ_star : E) :
    (MeasureTheory.volume : Measure E)
      {θ₀ : E | IsLpStable P p (linearizedSGDIterate lam H_hat θ_star θ₀) θ_star} = 0 :=
  addHaar_setOf_isLpStable_eq_zero (hbCLM := hbCLM) MeasureTheory.volume hindep hmeas hint hmean
    hsym hv_ne hv hμ hlam hp θ_star

private noncomputable def strictSaddleDiagOp (d : Fin 2 → ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)
  (e.symm : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
    ((ContinuousLinearMap.pi fun i ↦ d i • ContinuousLinearMap.proj i).comp
      (e : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ)))

private lemma strictSaddleDiagOp_apply (d : Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    strictSaddleDiagOp d x i = d i * x i := by
  simp [strictSaddleDiagOp]

private lemma strictSaddleDiagOp_symm (d : Fin 2 → ℝ) (u w : EuclideanSpace ℝ (Fin 2)) :
    ⟪strictSaddleDiagOp d u, w⟫_ℝ = ⟪u, strictSaddleDiagOp d w⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, strictSaddleDiagOp_apply,
    Fin.sum_univ_two]
  ring

/-- **Unconditional non-degenerate joint-hypothesis witness for Theorem 2, Part 2**:
on `E = EuclideanSpace ℝ (Fin 2)` equipped with Lebesgue `volume` and the i.i.d. Bernoulli
process `bernoulliProductMeasure`, the non-constant symmetric step Hessian
`H_hat t ω = diag(if ω t then 2 else 0, if ω t then -2 else 0)` has symmetric expectation
`H = diag(1, -1)` with negative eigenvalue `-1 < 0`, so the set of $L_p$-stable initializations
has `volume` zero for every `lam > 0` and every `p ≥ 1`. -/
theorem exists_strictSaddle_volume_isLpStable_zero :
    ∃ (_ : MeasurableSpace (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
      (_ : BorelSpace (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
      (H_hat : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      iIndepFun H_hat bernoulliProductMeasure ∧
      (∀ t, IdentDistrib (H_hat t) (H_hat 0)
        bernoulliProductMeasure bernoulliProductMeasure) ∧
      (∀ t ω u w, ⟪H_hat t ω u, w⟫_ℝ = ⟪u, H_hat t ω w⟫_ℝ) ∧
      (∀ t, ∫ ω, H_hat t ω ∂bernoulliProductMeasure = H) ∧
      (H_hat 0 (fun _ ↦ true) ≠ H_hat 0 (fun _ ↦ false)) ∧
      (∃ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 ∧ H v = (-1 : ℝ) • v) ∧
      (∀ {lam : ℝ}, 0 < lam → ∀ {p : ℝ}, 1 ≤ p →
        (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 2)))
          {θ₀ : EuclideanSpace ℝ (Fin 2) |
            IsLpStable bernoulliProductMeasure p
              (linearizedSGDIterate lam H_hat 0 θ₀) 0} = 0) := by
  let : MeasurableSpace (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    borel _
  have hbCLM : BorelSpace (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    ⟨rfl⟩
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    strictSaddleDiagOp ![2, -2]
  let indBool : Bool → ℝ := fun b ↦ if b then 1 else 0
  let H_hat : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun t ω ↦ indBool (ω t) • A
  let H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • A
  have hmeas : ∀ t, Measurable (H_hat t) := fun t ↦
    (Measurable.of_discrete (f := fun b : Bool ↦ indBool b • A)).comp (measurable_pi_apply t)
  have hindep : iIndepFun H_hat bernoulliProductMeasure :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ uniformBoolMeasure)
      (X := fun _ (b : Bool) ↦ indBool b • A) (fun _ ↦ Measurable.of_discrete)
  have hident : ∀ t,
      IdentDistrib (H_hat t) (H_hat 0) bernoulliProductMeasure bernoulliProductMeasure :=
    fun t ↦ identDistrib_eval_bernoulli (fun b ↦ indBool b • A) Measurable.of_discrete t
  have hsym_hat : ∀ t ω u w, ⟪H_hat t ω u, w⟫_ℝ = ⟪u, H_hat t ω w⟫_ℝ := by
    intro t ω u w
    simp only [H_hat, smul_apply, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [strictSaddleDiagOp_symm]
  have hint_ind : ∀ t, Integrable (fun ω : ℕ → Bool ↦ indBool (ω t)) bernoulliProductMeasure :=
    fun t ↦ Integrable.of_bound
      ((Measurable.of_discrete (f := indBool)).comp (measurable_pi_apply t)).aestronglyMeasurable
      1 (Eventually.of_forall fun ω ↦ by cases ω t <;> simp [indBool])
  have hint : ∀ t, Integrable (H_hat t) bernoulliProductMeasure :=
    fun t ↦ (hint_ind t).smul_const A
  have hmean : ∀ t, ∫ ω, H_hat t ω ∂bernoulliProductMeasure = H := by
    intro t
    have hmp : MeasurePreserving (Function.eval t) bernoulliProductMeasure uniformBoolMeasure :=
      measurePreserving_eval_infinitePi (fun _ : ℕ ↦ uniformBoolMeasure) t
    have hint_scalar : (∫ ω, indBool (ω t) ∂bernoulliProductMeasure) = (1 / 2 : ℝ) := by
      have hmap : Measure.map (Function.eval t) bernoulliProductMeasure = uniformBoolMeasure :=
        hmp.map_eq
      have heq :
          (∫ ω, indBool (ω t) ∂bernoulliProductMeasure) =
            ∫ b, indBool b ∂Measure.map (Function.eval t) bernoulliProductMeasure :=
        (integral_map (measurable_pi_apply t).aemeasurable
          (Measurable.of_discrete (f := indBool)).aestronglyMeasurable).symm
      rw [heq, hmap, integral_uniformBoolMeasure]
      norm_num [indBool]
    change (∫ ω, indBool (ω t) • A ∂bernoulliProductMeasure) = (1 / 2 : ℝ) • A
    rw [integral_smul_const, hint_scalar]
  have hsym : ∀ u w, ⟪H u, w⟫_ℝ = ⟪u, H w⟫_ℝ := by
    intro u w
    simp only [H, smul_apply, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [strictSaddleDiagOp_symm]
  have hnonconst : H_hat 0 (fun _ ↦ true) ≠ H_hat 0 (fun _ ↦ false) := by
    intro heq
    have h0 := congrArg (fun T ↦ T (EuclideanSpace.single 0 (1 : ℝ)) 0) heq
    simp [H_hat, indBool, A, strictSaddleDiagOp_apply] at h0
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have hv_ne : v ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h0
    simp [v] at h1
  have hv_eig : H v = (-1 : ℝ) • v := by
    ext i
    fin_cases i <;>
      simp [H, A, v, strictSaddleDiagOp_apply]
  refine ⟨inferInstance, hbCLM, H_hat, H, hindep, hident, hsym_hat, hmean, hnonconst,
    ⟨v, hv_ne, hv_eig⟩, fun {lam} hlam {p} hp ↦ ?_⟩
  exact volume_setOf_isLpStable_eq_zero (hbCLM := hbCLM) hindep hmeas hint hmean hsym
    hv_ne hv_eig (by norm_num) hlam hp 0

end MeasureZeroStability

end Papers.arxiv_2303_13093
