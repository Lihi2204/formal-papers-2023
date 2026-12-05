module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dietmar Ferger, "Supremal inequalities for
   convex M-estimators with applications to complete and quick convergence", arXiv:2311.17623
   (v1), https://arxiv.org/abs/2311.17623. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2311_17623.AsymptoticTailBounds
public import Papers.arxiv_2311_17623.Basic
public import Papers.arxiv_2311_17623.ConvergenceRates
public import Papers.arxiv_2311_17623.ExponentialBounds
public import Papers.arxiv_2311_17623.QuantileBounds

import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Largest-Minimizer Duality for Exponential, Quantile, and Asymptotic Bounds

This module formalizes the largest-minimizer (`m̌_n = largestConvexMEstimator h t₀ X n`) duals
stated in the closing remark of Dietmar Ferger, "Supremal inequalities for convex M-estimators with
applications to complete and quick convergence" (`arXiv:2311.17623v1`, Section 6, lines 928–929)
for Sections 2, 4, and 5 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`);
the Section 6 polynomial and Petrov–Katz duals live in `LargestMinimizerPolynomial.lean`.

## Main declarations

* `Papers.arxiv_2311_17623.HasBoundedLeftDeriv`,
  `Papers.arxiv_2311_17623.HasLinearLeftDerivLowerBound`: left-derivative counterparts of `(5)`
  and `(39)`.
* `Papers.arxiv_2311_17623.min_leftDeriv_pos_of_unique_argmin`,
  `Papers.arxiv_2311_17623.sup_largestConvexMEstimator_sub_tail_bound`,
  `Papers.arxiv_2311_17623.inf_largestConvexMEstimator_sub_tail_bound`,
  `Papers.arxiv_2311_17623.sup_abs_largestConvexMEstimator_sub_tail_bound`,
  `Papers.arxiv_2311_17623.sup_and_inf_largestConvexMEstimator_tail_bound_of_mgf`,
  `Papers.arxiv_2311_17623.sup_abs_largestConvexMEstimator_tail_bound_of_mgf`: Section 2
  exponential and MGF duals (Theorem 1 `(7)`–`(9)` and Remark `\label{moment}` `(22)`,
  `(24)`–`(26)`).
* `Papers.arxiv_2311_17623.largestArgmin_shiftCriterion_checkLoss`,
  `Papers.arxiv_2311_17623.largestArgmin_shiftCriterion_checkLoss_of_unique`,
  `Papers.arxiv_2311_17623.largestConvexMEstimator_checkLoss_mem_quantiles`,
  `Papers.arxiv_2311_17623.largestConvexMEstimator_checkLoss_eq_empiricalUpperQuantile`,
  `Papers.arxiv_2311_17623.sup_abs_largestEmpiricalQuantile_sub_tail_bound`,
  `Papers.arxiv_2311_17623.abs_largestEmpiricalQuantile_sub_tail_bound`,
  `Papers.arxiv_2311_17623.sup_abs_empiricalUpperQuantile_sub_tail_bound`,
  `Papers.arxiv_2311_17623.abs_empiricalUpperQuantile_sub_tail_bound`: Section 4
  largest-quantile and upper-quantile identification and inequalities `(34)`–`(35)` with
  `F((q_α ± x)-)`.
* `Papers.arxiv_2311_17623.convergesCompletely_sup_largestConvexMEstimator`,
  `Papers.arxiv_2311_17623.ae_tendsto_largestConvexMEstimator_of_unique_argmin`,
  `Papers.arxiv_2311_17623.
    convergesRCompletely_largestConvexMEstimator_of_linearLeftDerivLowerBound`,
  `Papers.arxiv_2311_17623.ae_tendsto_rpow_mul_sup_abs_largest_sub_zero`,
  `Papers.arxiv_2311_17623.ae_eventually_sup_abs_largest_le_sqrt_log`,
  `Papers.arxiv_2311_17623.convergesRQuickly_largestConvexMEstimator_of_unique_argmin`,
  `Papers.arxiv_2311_17623.limsup_sup_largest_tail_bound_of_scaled_leftDeriv`,
  `Papers.arxiv_2311_17623.limsup_inf_largest_tail_bound_of_scaled_leftDeriv`,
  `Papers.arxiv_2311_17623.limsup_sup_abs_largest_tail_bound_of_scaled_leftDeriv`,
  `Papers.arxiv_2311_17623.tight_sup_abs_largest_of_tendsto_atTop`,
  `Papers.arxiv_2311_17623.tight_sup_and_inf_largest_of_tendsto_atTop`,
  `Papers.arxiv_2311_17623.exists_linearLeftDerivLowerBound_of_hasDerivAt_lt_one`,
  `Papers.arxiv_2311_17623.exists_linearLeftDerivLowerBound_of_hasDerivAt`: Section 5 complete
  (`(38)`), `r`-complete (Corollary 1, `(40)`–`(43)`), `o(n^{-γ})` a.s.,
  `O(n^{-1/2} \sqrt{\log n})` (Corollary 2, `(44)`), `r`-quick (`(45)`, Corollary 3), `EReal`
  asymptotic tail (Corollary 4), tightness (Remark `\label{conj}`), and pivotal Lemma 1
  (`(48)`, `(50)`–`(53)`) duals.

## Source correspondence

* `supremal.tex`, Section 6 closing remark (lines 928–929) applied to Sections 2, 4, and 5.

## Formalization notes

* Remark `\label{moment}` (`(22)`): retains the two-sided MGF interval `θ ∈ (-θ₀, θ₀)` refinement
  from `ExponentialBounds.lean` (see `Papers/arxiv_2311_17623/README.md`).
-/

public section

noncomputable section

namespace Papers.arxiv_2311_17623

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Pointwise Topology

/-! ### 1. Left-derivative predicates and reflection helpers -/

section PredicatesAndHelpers

/-- Boundedness condition `(5)` on the left derivative `D^- h(X_i, m + x)` for `x ≠ 0`
(`Section 6`, lines 928–929). -/
@[expose] def HasBoundedLeftDeriv {S : Type*} [MeasurableSpace S] (Q : Measure S)
    (h : S → ℝ → ℝ) (m : ℝ) (a b : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, x ≠ 0 → a x < b x ∧ ∀ᵐ s ∂Q, leftDeriv (h s) (m + x) ∈ Set.Icc (a x) (b x)

/-- Unfolding lemma for `HasBoundedLeftDeriv`. -/
theorem hasBoundedLeftDeriv_def {S : Type*} [MeasurableSpace S] (Q : Measure S)
    (h : S → ℝ → ℝ) (m : ℝ) (a b : ℝ → ℝ) :
    HasBoundedLeftDeriv Q h m a b =
      ∀ x : ℝ, x ≠ 0 → a x < b x ∧ ∀ᵐ s ∂Q, leftDeriv (h s) (m + x) ∈ Set.Icc (a x) (b x) :=
  rfl

/-- Linear lower bound `(39)` on the left derivative `D^- M` near `m`:
`0 < c`, `0 < δ`, and `c |x| ≤ |D^- M(m + x)|` for all `x ∈ [-δ, δ]`. -/
@[expose] def HasLinearLeftDerivLowerBound (M : ℝ → ℝ) (m c δ : ℝ) : Prop :=
  0 < c ∧ 0 < δ ∧ ∀ x ∈ Set.Icc (-δ) δ, c * |x| ≤ |leftDeriv M (m + x)|

/-- Unfolding lemma for `HasLinearLeftDerivLowerBound`. -/
theorem hasLinearLeftDerivLowerBound_def (M : ℝ → ℝ) (m c δ : ℝ) :
    HasLinearLeftDerivLowerBound M m c δ ↔
      0 < c ∧ 0 < δ ∧ ∀ x ∈ Set.Icc (-δ) δ, c * |x| ≤ |leftDeriv M (m + x)| :=
  Iff.rfl

private lemma convexOn_neg_arg {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) :
    ConvexOn ℝ univ (fun t ↦ f (-t)) :=
  hf.comp_linearMap (-LinearMap.id : ℝ →ₗ[ℝ] ℝ)

private lemma hasIntegrableOneSidedDerivs_neg_arg {S : Type*} [MeasurableSpace S]
    {Q : Measure S} {h : S → ℝ → ℝ} (hcvx : ∀ y, ConvexOn ℝ univ (h y))
    (hint : HasIntegrableOneSidedDerivs Q h) :
    HasIntegrableOneSidedDerivs Q (fun y t ↦ h y (-t)) := by
  intro t
  refine ⟨?_, ?_⟩
  · have hpt : (fun y ↦ rightDeriv (fun u ↦ h y (-u)) t) = fun y ↦ -leftDeriv (h y) (-t) :=
      funext fun y ↦ rightDeriv_neg_fun (hcvx y) t
    rw [hpt]; exact (hint (-t)).2.neg
  · have hpt : (fun y ↦ leftDeriv (fun u ↦ h y (-u)) t) = fun y ↦ -rightDeriv (h y) (-t) :=
      funext fun y ↦ leftDeriv_neg_fun (hcvx y) t
    rw [hpt]; exact (hint (-t)).1.neg

private lemma argminSet_criterionFun_neg_arg {S : Type*} [MeasurableSpace S]
    (Q : Measure S) (h : S → ℝ → ℝ) (t₀ : ℝ) :
    argminSet (criterionFun Q (fun y t ↦ h y (-t)) (-t₀)) = -argminSet (criterionFun Q h t₀) := by
  ext x
  simp only [mem_argminSet_iff, Set.mem_neg, criterionFun_def, neg_neg]
  exact ⟨fun hx t ↦ by simpa using hx (-t), fun hx t ↦ by simpa using hx (-t)⟩

private lemma bddBelow_argminSet_neg_iff {f : ℝ → ℝ} :
    BddBelow (argminSet (fun t ↦ f (-t))) ↔ BddAbove (argminSet f) := by
  have hset : argminSet (fun t ↦ f (-t)) = -argminSet f := by
    ext x
    simp only [mem_argminSet_iff, Set.mem_neg]
    exact ⟨fun hx t ↦ by simpa using hx (-t), fun hx t ↦ by simpa using hx (-t)⟩
  rw [hset]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨-b, fun x hx ↦ ?_⟩
    have h1 := hb (Set.neg_mem_neg.mpr hx)
    linarith
  · rintro ⟨b, hb⟩
    refine ⟨-b, fun x hx ↦ ?_⟩
    rw [Set.mem_neg] at hx
    have h1 := hb hx
    linarith

private lemma hemp_neg_arg {S Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {h : S → ℝ → ℝ} {t₀ : ℝ} {X : ℕ → Ω → S}
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddAbove (argminSet (empiricalCriterion h t₀ X k ω))) :
    ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion (fun y t ↦ h y (-t)) (-t₀) X k ω)).Nonempty ∧
        BddBelow (argminSet (empiricalCriterion (fun y t ↦ h y (-t)) (-t₀) X k ω)) := by
  intro k hk
  filter_upwards [hemp k hk] with ω ⟨hne, htop⟩
  have hemp_fn : empiricalCriterion (fun y t ↦ h y (-t)) (-t₀) X k ω =
      fun t ↦ empiricalCriterion h t₀ X k ω (-t) := by
    ext t; simp [empiricalCriterion_def]
  rw [hemp_fn]
  refine ⟨?_, bddBelow_argminSet_neg_iff.mpr htop⟩
  have hset : argminSet (fun t ↦ empiricalCriterion h t₀ X k ω (-t)) =
      -argminSet (empiricalCriterion h t₀ X k ω) := by
    ext t; simp only [mem_argminSet_iff, Set.mem_neg]
    exact ⟨fun hx s ↦ by simpa using hx (-s), fun hx s ↦ by simpa using hx (-s)⟩
  rw [hset]; exact hne.neg

private lemma largest_sub_eq_neg_smallest_neg {S Ω : Type*}
    (h : S → ℝ → ℝ) (t₀ m : ℝ) (X : ℕ → Ω → S) (k : ℕ) (ω : Ω) :
    largestConvexMEstimator h t₀ X k ω - m =
      -(smallestConvexMEstimator (fun y t ↦ h y (-t)) (-t₀) X k ω - (-m)) := by
  have hemp_fn : empiricalCriterion (fun y t ↦ h y (-t)) (-t₀) X k ω =
      fun t ↦ empiricalCriterion h t₀ X k ω (-t) := by
    ext t; simp [empiricalCriterion_def]
  rw [largestConvexMEstimator_def, smallestConvexMEstimator_def, hemp_fn,
    largestArgmin_eq_neg_smallestArgmin]
  ring

private lemma hasBoundedRightDeriv_neg_arg {S : Type*} [MeasurableSpace S]
    {Q : Measure S} {h : S → ℝ → ℝ} (hcvx : ∀ s, ConvexOn ℝ univ (h s))
    {m : ℝ} {a b : ℝ → ℝ} (hbdd : HasBoundedLeftDeriv Q h m a b) :
    HasBoundedRightDeriv Q (fun y t ↦ h y (-t)) (-m) (fun u ↦ -b (-u)) (fun u ↦ -a (-u)) := by
  intro u hu
  obtain ⟨hab, hae⟩ := hbdd (-u) (neg_ne_zero.mpr hu)
  refine ⟨by linarith, ?_⟩
  filter_upwards [hae] with y hy
  have hrd : rightDeriv (fun t ↦ h y (-t)) (-m + u) = -leftDeriv (h y) (m - u) := by
    rw [rightDeriv_neg_fun (hcvx y)]; ring_nf
  rw [hrd, Set.mem_Icc]
  rw [Set.mem_Icc, show m + -u = m - u by ring] at hy
  exact ⟨by linarith [hy.2], by linarith [hy.1]⟩

private lemma tendsto_neg_comp_nhdsLT {f : ℝ → ℝ} {L : ℝ}
    (hf : Tendsto f (𝓝[<] 0) (𝓝 L)) :
    Tendsto (fun u : ℝ ↦ -f (-u)) (𝓝[>] 0) (𝓝 (-L)) := by
  have hneg0 : Tendsto (fun u : ℝ ↦ -u) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hneg : Tendsto (fun u : ℝ ↦ -u) (𝓝[>] 0) (𝓝[<] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hneg0, eventually_nhdsWithin_of_forall fun _ hu ↦ neg_lt_zero.mpr hu⟩
  exact (hf.comp hneg).neg

private lemma tendsto_neg_comp_nhdsGT {f : ℝ → ℝ} {L : ℝ}
    (hf : Tendsto f (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun u : ℝ ↦ -f (-u)) (𝓝[<] 0) (𝓝 (-L)) := by
  have hneg0 : Tendsto (fun u : ℝ ↦ -u) (𝓝[<] 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hneg : Tendsto (fun u : ℝ ↦ -u) (𝓝[<] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hneg0, eventually_nhdsWithin_of_forall fun _ hu ↦ neg_pos.mpr hu⟩
  exact (hf.comp hneg).neg

end PredicatesAndHelpers

/-! ### 2. Section 2 duals: Theorem 1 `(7)`–`(9)` and Remark `\label{moment}` -/

section ExponentialDuals

/-- If `m` is the unique minimizer of a convex function `f : ℝ → ℝ`, then for every `x > 0`
both `D^- f(m + x) > 0` and `-D^- f(m - x) > 0` (`Section 6`, lines 928–929). -/
theorem min_leftDeriv_pos_of_unique_argmin {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    {m : ℝ} (huniq : argminSet f = {m}) {x : ℝ} (hx : 0 < x) :
    0 < min (leftDeriv f (m + x)) (-leftDeriv f (m - x)) := by
  let g : ℝ → ℝ := fun t ↦ f (-t)
  have hg : ConvexOn ℝ univ g := convexOn_neg_arg hf
  have huniq_neg : argminSet g = {-m} := by
    have hset : argminSet g = -argminSet f := by
      ext u
      simp only [mem_argminSet_iff, Set.mem_neg, g]
      exact ⟨fun hu s ↦ by simpa using hu (-s), fun hu s ↦ by simpa using hu (-s)⟩
    rw [hset, huniq, Set.neg_singleton]
  have hpos := min_rightDeriv_pos_of_unique_argmin hg huniq_neg hx
  have hrd1 : rightDeriv g (-m + x) = -leftDeriv f (m - x) := by
    dsimp [g]; rw [rightDeriv_neg_fun hf]; ring_nf
  have hrd2 : -rightDeriv g (-m - x) = leftDeriv f (m + x) := by
    dsimp [g]; rw [rightDeriv_neg_fun hf]; ring_nf
  rw [hrd1, hrd2, min_comm] at hpos
  exact hpos

/-- **Largest-minimizer Theorem 1 `(7)`** (`\label{i1}`, `Section 6`, lines 928–929): upper-tail
exponential supremal bound for `sup_{k ≥ n} (m̌_k - m)`. -/
theorem sup_largestConvexMEstimator_sub_tail_bound
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {Q : Measure S} [IsProbabilityMeasure Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} (hm : m ∈ argminSet (criterionFun Q h t₀))
    {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddAbove (argminSet (empiricalCriterion h t₀ X k ω)))
    {a b : ℝ → ℝ} (hbdd : HasBoundedLeftDeriv Q h m a b)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    P.real {ω | ∃ k ≥ n, x < largestConvexMEstimator h t₀ X k ω - m} ≤
      Real.exp (-2 * (b x - a x) ^ (-2 : ℝ) * (n : ℝ) *
        (leftDeriv (criterionFun Q h t₀) (m + x)) ^ 2) := by
  let h_neg : S → ℝ → ℝ := fun y t ↦ h y (-t)
  have hm_neg : -m ∈ argminSet (criterionFun Q h_neg (-t₀)) := by
    rw [argminSet_criterionFun_neg_arg]; exact Set.neg_mem_neg.mpr hm
  have hmain := inf_smallestConvexMEstimator_sub_tail_bound
    (fun t ↦ hmeas (-t)) (fun y ↦ convexOn_neg_arg (hcvx y))
    (hasIntegrableOneSidedDerivs_neg_arg hcvx hint) hm_neg hX hindep hlaw
    (hemp_neg_arg hemp) (hasBoundedRightDeriv_neg_arg hcvx hbdd) hn hx
  have hev : {ω | ∃ k ≥ n, x < largestConvexMEstimator h t₀ X k ω - m} =
      {ω | ∃ k ≥ n, smallestConvexMEstimator h_neg (-t₀) X k ω - (-m) < -x} := by
    ext ω; simp only [mem_ofPred_eq]
    refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
    rw [largest_sub_eq_neg_smallest_neg]; constructor <;> intro h <;> linarith
  have hcrit_eq : criterionFun Q h_neg (-t₀) = fun t ↦ criterionFun Q h t₀ (-t) := by
    ext t; simp [criterionFun_def, h_neg]
  have hM_cvx := convexOn_criterionFun Q h hmeas hcvx hint t₀
  have hrd : rightDeriv (criterionFun Q h_neg (-t₀)) (-m - x) =
      -leftDeriv (criterionFun Q h t₀) (m + x) := by
    rw [hcrit_eq, rightDeriv_neg_fun hM_cvx]; ring_nf
  rw [hev]
  refine hmain.trans_eq ?_
  rw [hrd, neg_sq]
  congr 3; ring_nf

/-- **Largest-minimizer Theorem 1 `(8)`** (`\label{i2}`, `Section 6`, lines 928–929): lower-tail
exponential supremal bound for `inf_{k ≥ n} (m̌_k - m)`. -/
theorem inf_largestConvexMEstimator_sub_tail_bound
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {Q : Measure S} [IsProbabilityMeasure Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} (hm : m ∈ argminSet (criterionFun Q h t₀))
    {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddAbove (argminSet (empiricalCriterion h t₀ X k ω)))
    {a b : ℝ → ℝ} (hbdd : HasBoundedLeftDeriv Q h m a b)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    P.real {ω | ∃ k ≥ n, largestConvexMEstimator h t₀ X k ω - m < -x} ≤
      Real.exp (-2 * (b (-x) - a (-x)) ^ (-2 : ℝ) * (n : ℝ) *
        (leftDeriv (criterionFun Q h t₀) (m - x)) ^ 2) := by
  let h_neg : S → ℝ → ℝ := fun y t ↦ h y (-t)
  have hm_neg : -m ∈ argminSet (criterionFun Q h_neg (-t₀)) := by
    rw [argminSet_criterionFun_neg_arg]; exact Set.neg_mem_neg.mpr hm
  have hmain := sup_smallestConvexMEstimator_sub_tail_bound
    (fun t ↦ hmeas (-t)) (fun y ↦ convexOn_neg_arg (hcvx y))
    (hasIntegrableOneSidedDerivs_neg_arg hcvx hint) hm_neg hX hindep hlaw
    (hemp_neg_arg hemp) (hasBoundedRightDeriv_neg_arg hcvx hbdd) hn hx
  have hev : {ω | ∃ k ≥ n, largestConvexMEstimator h t₀ X k ω - m < -x} =
      {ω | ∃ k ≥ n, x < smallestConvexMEstimator h_neg (-t₀) X k ω - (-m)} := by
    ext ω; simp only [mem_ofPred_eq]
    refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
    rw [largest_sub_eq_neg_smallest_neg]; constructor <;> intro h <;> linarith
  have hcrit_eq : criterionFun Q h_neg (-t₀) = fun t ↦ criterionFun Q h t₀ (-t) := by
    ext t; simp [criterionFun_def, h_neg]
  have hM_cvx := convexOn_criterionFun Q h hmeas hcvx hint t₀
  have hrd : rightDeriv (criterionFun Q h_neg (-t₀)) (-m + x) =
      -leftDeriv (criterionFun Q h t₀) (m - x) := by
    rw [hcrit_eq, rightDeriv_neg_fun hM_cvx]; ring_nf
  rw [hev]
  refine hmain.trans_eq ?_
  rw [hrd, neg_sq]
  congr 3; ring_nf

/-- **Largest-minimizer Theorem 1 `(9)`** (`\label{i3}`, `Section 6`, lines 928–929): two-sided
exponential supremal bound for `sup_{k ≥ n} |m̌_k - m|` with `D^+` replaced by `D^-`. -/
theorem sup_abs_largestConvexMEstimator_sub_tail_bound
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {Q : Measure S} [IsProbabilityMeasure Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} (hm : m ∈ argminSet (criterionFun Q h t₀))
    {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddAbove (argminSet (empiricalCriterion h t₀ X k ω)))
    {a b : ℝ → ℝ} (hbdd : HasBoundedLeftDeriv Q h m a b)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    P.real {ω | ∃ k ≥ n, x < |largestConvexMEstimator h t₀ X k ω - m|} ≤
      2 * Real.exp (-2 *
        ((max (b x - a x) (b (-x) - a (-x))) ^ (-2 : ℝ)) * (n : ℝ) *
        (min (leftDeriv (criterionFun Q h t₀) (m + x))
          (-leftDeriv (criterionFun Q h t₀) (m - x))) ^ 2) := by
  let h_neg : S → ℝ → ℝ := fun y t ↦ h y (-t)
  have hm_neg : -m ∈ argminSet (criterionFun Q h_neg (-t₀)) := by
    rw [argminSet_criterionFun_neg_arg]; exact Set.neg_mem_neg.mpr hm
  have hmain := sup_abs_smallestConvexMEstimator_sub_tail_bound
    (fun t ↦ hmeas (-t)) (fun y ↦ convexOn_neg_arg (hcvx y))
    (hasIntegrableOneSidedDerivs_neg_arg hcvx hint) hm_neg hX hindep hlaw
    (hemp_neg_arg hemp) (hasBoundedRightDeriv_neg_arg hcvx hbdd) hn hx
  have hev : {ω | ∃ k ≥ n, x < |largestConvexMEstimator h t₀ X k ω - m|} =
      {ω | ∃ k ≥ n, x < |smallestConvexMEstimator h_neg (-t₀) X k ω - (-m)|} := by
    ext ω; simp only [mem_ofPred_eq]
    refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
    rw [largest_sub_eq_neg_smallest_neg, abs_neg]
  have hcrit_eq : criterionFun Q h_neg (-t₀) = fun t ↦ criterionFun Q h t₀ (-t) := by
    ext t; simp [criterionFun_def, h_neg]
  have hM_cvx := convexOn_criterionFun Q h hmeas hcvx hint t₀
  have hrd1 : rightDeriv (criterionFun Q h_neg (-t₀)) (-m + x) =
      -leftDeriv (criterionFun Q h t₀) (m - x) := by
    rw [hcrit_eq, rightDeriv_neg_fun hM_cvx]; ring_nf
  have hrd2 : -rightDeriv (criterionFun Q h_neg (-t₀)) (-m - x) =
      leftDeriv (criterionFun Q h t₀) (m + x) := by
    rw [hcrit_eq, rightDeriv_neg_fun hM_cvx]; ring_nf
  rw [hev]
  refine hmain.trans_eq ?_
  rw [hrd1, hrd2, min_comm, max_comm]
  congr 4; ring_nf

/-- **Largest-minimizer Remark `\label{moment}` (`(22)`, `(24)`–`(26)`, `\label{e1}`–`\label{e3}`)**
(`Section 6`, lines 928–929): one-sided and two-sided Cramér–Chernoff exponential supremal
bounds for `m̌_k` under local two-sided MGF finiteness of `D^- h(X_1, m + x)`. -/
theorem sup_and_inf_largestConvexMEstimator_tail_bound_of_mgf
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {Q : Measure S} [IsProbabilityMeasure Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} (huniq : argminSet (criterionFun Q h t₀) = {m})
    {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddAbove (argminSet (empiricalCriterion h t₀ X k ω)))
    {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hmgf : ∀ x ∈ Set.Icc (-x₀) x₀, ∃ θ₀ > 0, ∀ θ ∈ Set.Ioo (-θ₀) θ₀,
      Integrable (fun s ↦ Real.exp (θ * leftDeriv (h s) (m + x))) Q) :
    ∃ β₁ β₂ : ℝ → ℝ, (∀ x > 0, 0 < β₁ x) ∧ (∀ x > 0, 0 < β₂ x) ∧
      (∀ x > 0, ∀ n ≥ 1,
        P.real {ω | ∃ k ≥ n, x < largestConvexMEstimator h t₀ X k ω - m} ≤
          Real.exp (-β₁ x * (n : ℝ))) ∧
      (∀ x > 0, ∀ n ≥ 1,
        P.real {ω | ∃ k ≥ n, largestConvexMEstimator h t₀ X k ω - m < -x} ≤
          Real.exp (-β₂ x * (n : ℝ))) ∧
      (∀ x > 0, ∀ n ≥ 1,
        P.real {ω | ∃ k ≥ n, x < |largestConvexMEstimator h t₀ X k ω - m|} ≤
          2 * Real.exp (-min (β₁ x) (β₂ x) * (n : ℝ))) := by
  let h_neg : S → ℝ → ℝ := fun y t ↦ h y (-t)
  have huniq_neg : argminSet (criterionFun Q h_neg (-t₀)) = {-m} := by
    rw [argminSet_criterionFun_neg_arg, huniq, Set.neg_singleton]
  have hmgf_neg : ∀ x ∈ Set.Icc (-x₀) x₀, ∃ θ₀ > 0, ∀ θ ∈ Set.Ioo (-θ₀) θ₀,
      Integrable (fun s ↦ Real.exp (θ * rightDeriv (h_neg s) (-m + x))) Q := by
    intro x hx
    obtain ⟨θ₀, hθ₀, hint_θ⟩ := hmgf (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    refine ⟨θ₀, hθ₀, fun θ hθ ↦ ?_⟩
    have hint_neg := hint_θ (-θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    refine hint_neg.congr (Eventually.of_forall fun s ↦ ?_)
    have hrd : rightDeriv (h_neg s) (-m + x) = -leftDeriv (h s) (m + (-x)) := by
      dsimp [h_neg]; rw [rightDeriv_neg_fun (hcvx s)]; ring_nf
    dsimp only
    rw [hrd]; congr 1; ring
  obtain ⟨β₁, β₂, hβ₁, hβ₂, hsup, hinf, habs⟩ := sup_and_inf_tail_bound_of_mgf
    (fun t ↦ hmeas (-t)) (fun y ↦ convexOn_neg_arg (hcvx y))
    (hasIntegrableOneSidedDerivs_neg_arg hcvx hint) huniq_neg hX hindep hlaw
    (hemp_neg_arg hemp) hx₀ hmgf_neg
  refine ⟨β₂, β₁, hβ₂, hβ₁, fun x hx n hn ↦ ?_, fun x hx n hn ↦ ?_, fun x hx n hn ↦ ?_⟩
  · have hev : {ω | ∃ k ≥ n, x < largestConvexMEstimator h t₀ X k ω - m} =
        {ω | ∃ k ≥ n, smallestConvexMEstimator h_neg (-t₀) X k ω - (-m) < -x} := by
      ext ω; simp only [mem_ofPred_eq]
      refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
      rw [largest_sub_eq_neg_smallest_neg]; constructor <;> intro h <;> linarith
    rw [hev]
    exact hinf x hx n hn
  · have hev : {ω | ∃ k ≥ n, largestConvexMEstimator h t₀ X k ω - m < -x} =
        {ω | ∃ k ≥ n, x < smallestConvexMEstimator h_neg (-t₀) X k ω - (-m)} := by
      ext ω; simp only [mem_ofPred_eq]
      refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
      rw [largest_sub_eq_neg_smallest_neg]; constructor <;> intro h <;> linarith
    rw [hev]
    exact hsup x hx n hn
  · have hev : {ω | ∃ k ≥ n, x < |largestConvexMEstimator h t₀ X k ω - m|} =
        {ω | ∃ k ≥ n, x < |smallestConvexMEstimator h_neg (-t₀) X k ω - (-m)|} := by
      ext ω; simp only [mem_ofPred_eq]
      refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
      rw [largest_sub_eq_neg_smallest_neg, abs_neg]
    rw [hev, min_comm (β₂ x) (β₁ x)]
    exact habs x hx n hn

/-- **Largest-minimizer Remark `\label{moment}` (`(22)`, `(24)`–`(26)`)** (`Section 6`, lines
928–929): Cramér–Chernoff exponential supremal bound for `m̌_k` under local two-sided MGF
finiteness of `D^- h(X_1, m + x)`. -/
theorem sup_abs_largestConvexMEstimator_tail_bound_of_mgf
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {Q : Measure S} [IsProbabilityMeasure Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} (huniq : argminSet (criterionFun Q h t₀) = {m})
    {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddAbove (argminSet (empiricalCriterion h t₀ X k ω)))
    {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hmgf : ∀ x ∈ Set.Icc (-x₀) x₀, ∃ θ₀ > 0, ∀ θ ∈ Set.Ioo (-θ₀) θ₀,
      Integrable (fun s ↦ Real.exp (θ * leftDeriv (h s) (m + x))) Q) :
    ∃ β : ℝ → ℝ, (∀ x > 0, 0 < β x) ∧
      ∀ x > 0, ∀ n ≥ 1, P.real {ω | ∃ k ≥ n, x < |largestConvexMEstimator h t₀ X k ω - m|} ≤
        2 * Real.exp (-β x * (n : ℝ)) := by
  obtain ⟨β₁, β₂, hβ₁, hβ₂, _, _, h_abs⟩ :=
    sup_and_inf_largestConvexMEstimator_tail_bound_of_mgf hmeas hcvx hint huniq hX hindep hlaw
      hemp hx₀ hmgf
  exact ⟨fun x ↦ min (β₁ x) (β₂ x), fun x hx ↦ lt_min (hβ₁ x hx) (hβ₂ x hx), h_abs⟩

end ExponentialDuals

/-! ### 3. Section 4 dual: Largest empirical quantile supremal inequality `(34)`–`(35)` -/

section QuantileDual

/-- The largest minimizer of `shiftCriterion Q (checkLoss α)` is `Q.upperQuantile α`
(`Section 4` & `Section 6`, lines 928–929). -/
theorem largestArgmin_shiftCriterion_checkLoss (Q : Measure ℝ) [IsProbabilityMeasure Q]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    largestArgmin (shiftCriterion Q (checkLoss α)) = Q.upperQuantile α := by
  obtain ⟨hcomp, hne⟩ := isCompact_nonempty_argminSet_shiftCriterion (convexOn_checkLoss α)
    (hasIntegrableOneSidedDerivs_checkLoss Q α)
    (tendsto_checkLoss_atTop hα1) (tendsto_checkLoss_atBot hα0)
  have hbdd : BddAbove (argminSet (shiftCriterion Q (checkLoss α))) := hcomp.bddAbove
  have hv_cont := continuousOn_univ.mp ((convexOn_checkLoss α).continuousOn isOpen_univ)
  have hM_cvx := convexOn_criterionFun Q (fun x u ↦ checkLoss α (u - x))
    (fun s ↦ hv_cont.measurable.comp (measurable_const.sub measurable_id))
    (fun x ↦ (convexOn_checkLoss α).comp_affineMap (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ x))
    (hasIntegrableOneSidedDerivs_checkLoss Q α) 0
  have h_eq : shiftCriterion Q (checkLoss α) =
      criterionFun Q (fun x u ↦ checkLoss α (u - x)) 0 := by
    ext s; rw [shiftCriterion_def, criterionFun_def]; simp only [zero_sub]
  have hiff : ∀ t : ℝ,
      t ≤ largestArgmin (shiftCriterion Q (checkLoss α)) ↔ t ≤ Q.upperQuantile α := by
    intro t
    rw [h_eq]
    have hne' : (argminSet (criterionFun Q (fun x u ↦ checkLoss α (u - x)) 0)).Nonempty := by
      rwa [← h_eq]
    have hbdd' : BddAbove (argminSet (criterionFun Q (fun x u ↦ checkLoss α (u - x)) 0)) := by
      rwa [← h_eq]
    rw [le_largestArgmin_iff_leftDeriv_nonpos hM_cvx hne' hbdd' t, ← h_eq,
      leftDeriv_shiftCriterion_checkLoss, sub_nonpos,
      MeasureTheory.Measure.leftLim_cdf Q t,
      MeasureTheory.Measure.le_upperQuantile_iff Q hα0 hα1]
  exact le_antisymm ((hiff (largestArgmin (shiftCriterion Q (checkLoss α)))).mp le_rfl)
    ((hiff (Q.upperQuantile α)).mpr le_rfl)

/-- When the `α`-quantile is unique, `largestArgmin (shiftCriterion Q (checkLoss α))` coincides
with `Q.quantile α` (`Section 4` & `Section 6`, lines 928–929). -/
theorem largestArgmin_shiftCriterion_checkLoss_of_unique (Q : Measure ℝ)
    {α : ℝ} (huniq : argminSet (shiftCriterion Q (checkLoss α)) = {Q.quantile α}) :
    largestArgmin (shiftCriterion Q (checkLoss α)) = Q.quantile α := by
  rw [largestArgmin_def, huniq, csSup_singleton]

private lemma empiricalCriterion_checkLoss_eq_shiftCriterion {Ω : Type*}
    (X : ℕ → Ω → ℝ) (α : ℝ) {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    empiricalCriterion (fun x t ↦ checkLoss α (t - x)) 0 X k ω =
      shiftCriterion
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) (k - 1) : Measure ℝ)
        (checkLoss α) := by
  have hv_cont := continuousOn_univ.mp ((convexOn_checkLoss α).continuousOn isOpen_univ)
  ext t
  rw [empiricalCriterion_def, shiftCriterion_def]
  simp only [zero_sub]
  have hcont : Continuous fun y : ℝ ↦ checkLoss α (t - y) - checkLoss α (-y) :=
    (hv_cont.comp (continuous_const.sub continuous_id)).sub (hv_cont.comp continuous_neg)
  rw [TauCeti.Probability.integral_empiricalMeasure hcont.stronglyMeasurable,
    Nat.sub_add_cancel hk, smul_eq_mul, one_div]

/-- For sample size `k ≥ 1`, the largest convex M-estimator for `checkLoss α` equals the
empirical upper `α`-quantile
`((empiricalMeasure (fun i ↦ X i ω) (k - 1) : Measure ℝ)).upperQuantile α`
(`Section 4` & `Section 6`, lines 928–929). -/
theorem largestConvexMEstimator_checkLoss_eq_empiricalUpperQuantile {Ω : Type*}
    (X : ℕ → Ω → ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    largestConvexMEstimator (fun x t ↦ checkLoss α (t - x)) 0 X k ω =
      ((TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) (k - 1) :
        Measure ℝ)).upperQuantile α := by
  let Qk : Measure ℝ :=
    (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) (k - 1) : Measure ℝ)
  rw [largestConvexMEstimator_def, empiricalCriterion_checkLoss_eq_shiftCriterion X α hk ω,
    largestArgmin_shiftCriterion_checkLoss Qk hα0 hα1]

/-- For sample size `k ≥ 1`, `largestConvexMEstimator` for `checkLoss α` (`α ∈ (0, 1)`) lies in
the empirical `α`-quantile interval and dominates the lower empirical `α`-quantile (`Section 4`). -/
theorem largestConvexMEstimator_checkLoss_mem_quantiles {Ω : Type*}
    (X : ℕ → Ω → ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    let Qk : Measure ℝ :=
      (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) (k - 1) : Measure ℝ)
    let mMax := largestConvexMEstimator (fun x t ↦ checkLoss α (t - x)) 0 X k ω
    (Function.leftLim ⇑(cdf Qk) mMax ≤ α ∧ α ≤ cdf Qk mMax) ∧ Qk.quantile α ≤ mMax := by
  intro Qk mMax
  have hv_cont := continuousOn_univ.mp ((convexOn_checkLoss α).continuousOn isOpen_univ)
  have hemp_eq := empiricalCriterion_checkLoss_eq_shiftCriterion X α hk ω
  obtain ⟨hcomp, hne⟩ := isCompact_nonempty_argminSet_shiftCriterion (convexOn_checkLoss α)
    (hasIntegrableOneSidedDerivs_checkLoss Qk α)
    (tendsto_checkLoss_atTop hα1) (tendsto_checkLoss_atBot hα0)
  have hM_cvx := convexOn_criterionFun Qk (fun x u ↦ checkLoss α (u - x))
    (fun s ↦ hv_cont.measurable.comp (measurable_const.sub measurable_id))
    (fun x ↦ (convexOn_checkLoss α).comp_affineMap (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ x))
    (hasIntegrableOneSidedDerivs_checkLoss Qk α) 0
  have h_eq : shiftCriterion Qk (checkLoss α) =
      criterionFun Qk (fun x u ↦ checkLoss α (u - x)) 0 := by
    ext s; rw [shiftCriterion_def, criterionFun_def]; simp only [zero_sub]
  have hmMax_mem : mMax ∈ argminSet (shiftCriterion Qk (checkLoss α)) := by
    dsimp only [mMax]
    rw [largestConvexMEstimator_def, hemp_eq]
    exact largestArgmin_mem (h_eq ▸ hM_cvx) hne hcomp.bddAbove
  have hmMin_le : Qk.quantile α ≤ mMax := by
    rw [← smallestArgmin_shiftCriterion_checkLoss Qk hα0 hα1, smallestArgmin_def]
    exact csInf_le hcomp.bddBelow hmMax_mem
  exact ⟨(mem_argminSet_shiftCriterion_checkLoss_iff Qk α mMax).mp hmMax_mem, hmMin_le⟩

private lemma leftDeriv_checkLoss_sub_local (α s x : ℝ) :
    leftDeriv (fun u ↦ checkLoss α (u - x)) s =
      Set.indicator (Set.Iio s) (fun _ ↦ (1 : ℝ)) x - α := by
  have hfn : (fun u ↦ checkLoss α (u - x)) = fun u ↦ checkLoss α (u + (-x)) := by
    ext u; ring_nf
  have hd : HasDerivWithinAt (fun u ↦ checkLoss α (u + (-x)))
      (leftDeriv (checkLoss α) (s + (-x))) (Iio s) s := by
    rw [hasDerivWithinAt_iff_tendsto]
    have ht : Tendsto (fun u ↦ u + (-x)) (𝓝[Iio s] s) (𝓝[Iio (s + (-x))] (s + (-x))) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun u ↦ u + (-x))
        (((continuous_id.add continuous_const).tendsto s).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun u hu ↦ by
          change u + (-x) < s + (-x); change u < s at hu; linarith)
    refine ((hasDerivWithinAt_iff_tendsto.mp
      (hasDerivWithinAt_leftDeriv (convexOn_checkLoss α) (s + (-x)))).comp ht).congr
        fun u ↦ ?_
    dsimp only [Function.comp_def]
    ring_nf
  rw [hfn, leftDeriv_def, hd.derivWithin (uniqueDiffWithinAt_Iio s), leftDeriv_checkLoss]
  simp only [Set.indicator_apply, mem_Ioi, mem_Iio]
  split_ifs <;> linarith

/-- **Largest-minimizer supremal quantile inequality `(34)`** (`\label{q}`, `Section 4` &
`Section 6`, lines 928–929): for i.i.d. real `X_i ~ Q` and unique `α`-quantile
`q_α = Q.quantile α`, replacing `D^+` by `D^-` replaces `F(q_α ± x)` by left limits
`F((q_α ± x)-)` and `m̂_k` by the largest empirical `α`-quantile `m̌_k`. -/
theorem sup_abs_largestEmpiricalQuantile_sub_tail_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (huniq : argminSet (shiftCriterion Q (checkLoss α)) = {Q.quantile α})
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    0 < min (Function.leftLim ⇑(cdf Q) (Q.quantile α + x) - α)
        (α - Function.leftLim ⇑(cdf Q) (Q.quantile α - x)) ∧
      P.real {ω | ∃ k ≥ n,
        x < |largestConvexMEstimator (fun x t ↦ checkLoss α (t - x)) 0 X k ω - Q.quantile α|} ≤
        2 * Real.exp (-2 * (n : ℝ) *
          (min (Function.leftLim ⇑(cdf Q) (Q.quantile α + x) - α)
            (α - Function.leftLim ⇑(cdf Q) (Q.quantile α - x))) ^ 2) := by
  let h : ℝ → ℝ → ℝ := fun s t ↦ checkLoss α (t - s)
  have hv_cont := continuousOn_univ.mp ((convexOn_checkLoss α).continuousOn isOpen_univ)
  have hmeas : ∀ t, Measurable (fun s ↦ h s t) := fun t ↦
    hv_cont.measurable.comp (measurable_const.sub measurable_id)
  have hcvx : ∀ s, ConvexOn ℝ univ (h s) := fun s ↦
    (convexOn_checkLoss α).comp_affineMap (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ s)
  have hint : HasIntegrableOneSidedDerivs Q h := hasIntegrableOneSidedDerivs_checkLoss Q α
  have hM_eq : criterionFun Q h 0 = shiftCriterion Q (checkLoss α) := by
    ext t; rw [shiftCriterion_def, criterionFun_def]; dsimp only [h]; simp only [zero_sub]
  have hm : Q.quantile α ∈ argminSet (criterionFun Q h 0) := by
    rw [hM_eq, huniq]; exact mem_singleton _
  have hbdd : HasBoundedLeftDeriv Q h (Q.quantile α) (fun _ ↦ -α) (fun _ ↦ 1 - α) := by
    intro y _
    refine ⟨by linarith, Eventually.of_forall fun s ↦ ?_⟩
    dsimp only [h]
    rw [leftDeriv_checkLoss_sub_local]
    simp only [Set.indicator_apply]
    split_ifs <;> constructor <;> linarith
  have hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h 0 X k ω)).Nonempty ∧
        BddAbove (argminSet (empiricalCriterion h 0 X k ω)) := by
    intro k hk
    refine Eventually.of_forall fun ω ↦ ?_
    let Qk : Measure ℝ :=
      (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) (k - 1) : Measure ℝ)
    rw [show empiricalCriterion h 0 X k ω = shiftCriterion Qk (checkLoss α) from
      empiricalCriterion_checkLoss_eq_shiftCriterion X α hk ω]
    obtain ⟨hcomp, hne⟩ := isCompact_nonempty_argminSet_shiftCriterion (convexOn_checkLoss α)
      (hasIntegrableOneSidedDerivs_checkLoss Qk α)
      (tendsto_checkLoss_atTop hα1) (tendsto_checkLoss_atBot hα0)
    exact ⟨hne, hcomp.bddAbove⟩
  have hM_cvx := convexOn_criterionFun Q h hmeas hcvx hint 0
  have huniq' : argminSet (criterionFun Q h 0) = {Q.quantile α} := by rwa [hM_eq]
  have hd_pos := min_leftDeriv_pos_of_unique_argmin hM_cvx huniq' hx
  rw [hM_eq, leftDeriv_shiftCriterion_checkLoss, leftDeriv_shiftCriterion_checkLoss] at hd_pos
  have hd_eq : min (Function.leftLim ⇑(cdf Q) (Q.quantile α + x) - α)
      (α - Function.leftLim ⇑(cdf Q) (Q.quantile α - x)) =
      min (leftDeriv (criterionFun Q h 0) (Q.quantile α + x))
        (-leftDeriv (criterionFun Q h 0) (Q.quantile α - x)) := by
    rw [hM_eq, leftDeriv_shiftCriterion_checkLoss, leftDeriv_shiftCriterion_checkLoss]
    ring_nf
  refine ⟨by convert hd_pos using 2; ring, ?_⟩
  have hmain := sup_abs_largestConvexMEstimator_sub_tail_bound hmeas hcvx hint hm hX hindep hlaw
    hemp hbdd hn hx
  refine hmain.trans ?_
  have hA1 : (1 - α) - (-α) = 1 := by ring
  rw [hA1, max_self, Real.one_rpow, mul_one, ← hd_eq]

/-- **Largest-minimizer pointwise quantile bound `(35)`** (`\label{S}`, `Section 4` & `Section 6`,
lines 928–929): `k = n` specialization of `sup_abs_largestEmpiricalQuantile_sub_tail_bound`. -/
theorem abs_largestEmpiricalQuantile_sub_tail_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (huniq : argminSet (shiftCriterion Q (checkLoss α)) = {Q.quantile α})
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    P.real {ω | x < |largestConvexMEstimator (fun x t ↦ checkLoss α (t - x)) 0 X n ω -
      Q.quantile α|} ≤
      2 * Real.exp (-2 * (n : ℝ) *
        (min (Function.leftLim ⇑(cdf Q) (Q.quantile α + x) - α)
          (α - Function.leftLim ⇑(cdf Q) (Q.quantile α - x))) ^ 2) := by
  refine (measureReal_mono ?_).trans
    (sup_abs_largestEmpiricalQuantile_sub_tail_bound hX hindep hlaw hα0 hα1 huniq hn hx).2
  exact fun ω hω ↦ ⟨n, le_rfl, hω⟩

/-- **Largest-minimizer supremal upper-quantile inequality `(34)`** (`\label{q}`, `Section 4` &
`Section 6`, lines 928–929): for i.i.d. real `X_i ~ Q` and unique `α`-quantile
`q_α = Q.upperQuantile α`, replacing `D^+` by `D^-` replaces `F(q_α ± x)` by left limits
`F((q_α ± x)-)` and `F_k⁻¹(α)` by the empirical upper `α`-quantile `F_k⁻¹⁺(α)`. -/
theorem sup_abs_empiricalUpperQuantile_sub_tail_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (huniq : argminSet (shiftCriterion Q (checkLoss α)) = {Q.upperQuantile α})
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    0 < min (Function.leftLim ⇑(cdf Q) (Q.upperQuantile α + x) - α)
        (α - Function.leftLim ⇑(cdf Q) (Q.upperQuantile α - x)) ∧
      P.real {ω | ∃ k ≥ n,
        x < |((TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) (k - 1) :
          Measure ℝ)).upperQuantile α - Q.upperQuantile α|} ≤
        2 * Real.exp (-2 * (n : ℝ) *
          (min (Function.leftLim ⇑(cdf Q) (Q.upperQuantile α + x) - α)
            (α - Function.leftLim ⇑(cdf Q) (Q.upperQuantile α - x))) ^ 2) := by
  have hq_eq : Q.quantile α = Q.upperQuantile α := by
    rw [← smallestArgmin_shiftCriterion_checkLoss Q hα0 hα1, smallestArgmin_def, huniq,
      csInf_singleton]
  have huniq' : argminSet (shiftCriterion Q (checkLoss α)) = {Q.quantile α} := by
    rwa [hq_eq]
  have hmain := sup_abs_largestEmpiricalQuantile_sub_tail_bound hX hindep hlaw hα0 hα1 huniq' hn hx
  rw [hq_eq] at hmain
  have hset_eq : {ω | ∃ k ≥ n,
      x < |((TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) (k - 1) :
        Measure ℝ)).upperQuantile α - Q.upperQuantile α|} =
      {ω | ∃ k ≥ n,
        x < |largestConvexMEstimator (fun x t ↦ checkLoss α (t - x)) 0 X k ω -
          Q.upperQuantile α|} := by
    ext ω
    simp only [mem_ofPred_eq]
    refine exists_congr fun k ↦ and_congr_right fun hk ↦ ?_
    rw [largestConvexMEstimator_checkLoss_eq_empiricalUpperQuantile X hα0 hα1 (hn.trans hk) ω]
  rw [hset_eq]
  exact hmain

/-- **Largest-minimizer pointwise upper-quantile bound `(35)`** (`\label{S}`, `Section 4` &
`Section 6`, lines 928–929): `k = n` specialization of
`sup_abs_empiricalUpperQuantile_sub_tail_bound`. -/
theorem abs_empiricalUpperQuantile_sub_tail_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (huniq : argminSet (shiftCriterion Q (checkLoss α)) = {Q.upperQuantile α})
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    P.real {ω | x < |((TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) (n - 1) :
      Measure ℝ)).upperQuantile α - Q.upperQuantile α|} ≤
      2 * Real.exp (-2 * (n : ℝ) *
        (min (Function.leftLim ⇑(cdf Q) (Q.upperQuantile α + x) - α)
          (α - Function.leftLim ⇑(cdf Q) (Q.upperQuantile α - x))) ^ 2) := by
  refine (measureReal_mono ?_).trans
    (sup_abs_empiricalUpperQuantile_sub_tail_bound hX hindep hlaw hα0 hα1 huniq hn hx).2
  exact fun ω hω ↦ ⟨n, le_rfl, hω⟩

end QuantileDual

/-! ### 4. Section 5 duals: complete `(38)`, `r`-complete `(40)`–`(43)`, LIL, `r`-quick, Cor 4 -/

section ConvergenceRateDuals

/-- **Largest-minimizer complete convergence (`(38)` / `\label{cc}` dual)** (`Section 6`, lines
928–929): `sup_{k ≥ n} |m̌_k - m| → 0` `P`-completely. -/
theorem convergesCompletely_sup_largestConvexMEstimator
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {Q : Measure S} [IsProbabilityMeasure Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} (huniq : argminSet (criterionFun Q h t₀) = {m})
    {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddAbove (argminSet (empiricalCriterion h t₀ X k ω)))
    {a b : ℝ → ℝ} (hbdd : HasBoundedLeftDeriv Q h m a b)
    {ε : ℝ} (hε : 0 < ε) :
    Summable fun n : ℕ ↦ P.real {ω | ∃ k ≥ n, ε < |largestConvexMEstimator h t₀ X k ω - m|} := by
  let h_neg : S → ℝ → ℝ := fun y t ↦ h y (-t)
  have huniq_neg : argminSet (criterionFun Q h_neg (-t₀)) = {-m} := by
    rw [argminSet_criterionFun_neg_arg, huniq, Set.neg_singleton]
  have hmain := convergesCompletely_sup_smallestConvexMEstimator
    (fun t ↦ hmeas (-t)) (fun y ↦ convexOn_neg_arg (hcvx y))
    (hasIntegrableOneSidedDerivs_neg_arg hcvx hint) huniq_neg hX hindep hlaw
    (hemp_neg_arg hemp) (hasBoundedRightDeriv_neg_arg hcvx hbdd) hε
  refine hmain.congr fun n ↦ ?_
  have hev : {ω | ∃ k ≥ n, ε < |smallestConvexMEstimator h_neg (-t₀) X k ω - (-m)|} =
      {ω | ∃ k ≥ n, ε < |largestConvexMEstimator h t₀ X k ω - m|} := by
    ext ω; simp only [mem_ofPred_eq]
    refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
    rw [largest_sub_eq_neg_smallest_neg, abs_neg]
  rw [hev]

/-- **Largest-minimizer almost sure consistency** (`Section 6`, lines 928–929):
`m̌_n → m` `P`-almost surely. -/
theorem ae_tendsto_largestConvexMEstimator_of_unique_argmin
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {Q : Measure S} [IsProbabilityMeasure Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} (huniq : argminSet (criterionFun Q h t₀) = {m})
    {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddAbove (argminSet (empiricalCriterion h t₀ X k ω)))
    {a b : ℝ → ℝ} (hbdd : HasBoundedLeftDeriv Q h m a b) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ largestConvexMEstimator h t₀ X n ω) atTop (𝓝 m) := by
  refine ae_tendsto_of_convergesCompletely ((convergesCompletely_def _ _ _).mpr fun ε hε ↦ ?_)
  refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (convergesCompletely_sup_largestConvexMEstimator hmeas hcvx hint huniq hX hindep hlaw
      hemp hbdd hε)
  exact measureReal_mono fun ω hω ↦ ⟨n, le_rfl, hω⟩

private lemma hasLinearRightDerivLowerBound_neg_arg {S : Type*} [MeasurableSpace S]
    {Q : Measure S} {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m c δ : ℝ} (hlb : HasLinearLeftDerivLowerBound (criterionFun Q h t₀) m c δ) :
    HasLinearRightDerivLowerBound (criterionFun Q (fun y t ↦ h y (-t)) (-t₀)) (-m) c δ := by
  have hM_cvx := convexOn_criterionFun Q h hmeas hcvx hint t₀
  refine (hasLinearRightDerivLowerBound_def _ _ _ _).mpr ⟨hlb.1, hlb.2.1, fun x hx ↦ ?_⟩
  have hcrit_eq : criterionFun Q (fun s t ↦ h s (-t)) (-t₀) =
      fun t ↦ criterionFun Q h t₀ (-t) := by
    ext t; simp [criterionFun_def]
  have hrd : rightDeriv (criterionFun Q (fun s t ↦ h s (-t)) (-t₀)) (-m + x) =
      -leftDeriv (criterionFun Q h t₀) (m + (-x)) := by
    rw [hcrit_eq, rightDeriv_neg_fun hM_cvx]; ring_nf
  rw [hrd, abs_neg, show |x| = |-x| from (abs_neg x).symm]
  exact hlb.2.2 (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩

private lemma cor1_neg_hyps
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {Q : Measure S} {P : Measure Ω}
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} (hm : m ∈ argminSet (criterionFun Q h t₀))
    {X : ℕ → Ω → S}
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddAbove (argminSet (empiricalCriterion h t₀ X k ω)))
    {a b : ℝ → ℝ} (hbdd : HasBoundedLeftDeriv Q h m a b)
    {a_plus a_minus b_plus b_minus : ℝ}
    (ha_plus : Tendsto a (𝓝[>] 0) (𝓝 a_plus)) (ha_minus : Tendsto a (𝓝[<] 0) (𝓝 a_minus))
    (hb_plus : Tendsto b (𝓝[>] 0) (𝓝 b_plus)) (hb_minus : Tendsto b (𝓝[<] 0) (𝓝 b_minus))
    {c δ : ℝ} (hlb : HasLinearLeftDerivLowerBound (criterionFun Q h t₀) m c δ) :
    let h_neg : S → ℝ → ℝ := fun y t ↦ h y (-t)
    (∀ t, Measurable (fun s ↦ h_neg s t)) ∧
    (∀ s, ConvexOn ℝ univ (h_neg s)) ∧
    HasIntegrableOneSidedDerivs Q h_neg ∧
    (-m ∈ argminSet (criterionFun Q h_neg (-t₀))) ∧
    (∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h_neg (-t₀) X k ω)).Nonempty ∧
        BddBelow (argminSet (empiricalCriterion h_neg (-t₀) X k ω))) ∧
    HasBoundedRightDeriv Q h_neg (-m) (fun u ↦ -b (-u)) (fun u ↦ -a (-u)) ∧
    Tendsto (fun u : ℝ ↦ -b (-u)) (𝓝[>] 0) (𝓝 (-b_minus)) ∧
    Tendsto (fun u : ℝ ↦ -b (-u)) (𝓝[<] 0) (𝓝 (-b_plus)) ∧
    Tendsto (fun u : ℝ ↦ -a (-u)) (𝓝[>] 0) (𝓝 (-a_minus)) ∧
    Tendsto (fun u : ℝ ↦ -a (-u)) (𝓝[<] 0) (𝓝 (-a_plus)) ∧
    HasLinearRightDerivLowerBound (criterionFun Q h_neg (-t₀)) (-m) c δ :=
  ⟨fun t ↦ hmeas (-t), fun y ↦ convexOn_neg_arg (hcvx y),
    hasIntegrableOneSidedDerivs_neg_arg hcvx hint,
    (argminSet_criterionFun_neg_arg Q h t₀).symm ▸ Set.neg_mem_neg.mpr hm,
    hemp_neg_arg hemp, hasBoundedRightDeriv_neg_arg hcvx hbdd,
    tendsto_neg_comp_nhdsLT hb_minus, tendsto_neg_comp_nhdsGT hb_plus,
    tendsto_neg_comp_nhdsLT ha_minus, tendsto_neg_comp_nhdsGT ha_plus,
    hasLinearRightDerivLowerBound_neg_arg hmeas hcvx hint hlb⟩

/-- **Largest-minimizer Corollary 1 (`(40)`–`(43)`, `\label{rcomplconv}` dual)** (`Section 6`,
lines 928–929): polynomial `r`-complete convergence rate `sup_{k ≥ n} |m̌_k - m| = o(n^{-γ})`
`P`-`r`-completely for all `γ < 1 / 2` and `r : ℝ`. -/
theorem convergesRCompletely_largestConvexMEstimator_of_linearLeftDerivLowerBound
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {Q : Measure S} [IsProbabilityMeasure Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} (hm : m ∈ argminSet (criterionFun Q h t₀))
    {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddAbove (argminSet (empiricalCriterion h t₀ X k ω)))
    {a b : ℝ → ℝ} (hbdd : HasBoundedLeftDeriv Q h m a b)
    {a_plus a_minus b_plus b_minus : ℝ}
    (ha_plus : Tendsto a (𝓝[>] 0) (𝓝 a_plus)) (ha_minus : Tendsto a (𝓝[<] 0) (𝓝 a_minus))
    (hb_plus : Tendsto b (𝓝[>] 0) (𝓝 b_plus)) (hb_minus : Tendsto b (𝓝[<] 0) (𝓝 b_minus))
    {c δ : ℝ} (hlb : HasLinearLeftDerivLowerBound (criterionFun Q h t₀) m c δ)
    {γ r : ℝ} (hγ : γ < 1 / 2) {ε : ℝ} (hε : 0 < ε) :
    Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ (r - 1)) *
      P.real {ω | ∃ k ≥ n, ε < ((n + 1 : ℝ) ^ γ) * |largestConvexMEstimator h t₀ X k ω - m|} := by
  let h_neg : S → ℝ → ℝ := fun y t ↦ h y (-t)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    cor1_neg_hyps hmeas hcvx hint hm hemp hbdd ha_plus ha_minus hb_plus hb_minus hlb
  have hmain := convergesRCompletely_of_linearRightDerivLowerBound (r := r)
    h1 h2 h3 h4 hX hindep hlaw h5 h6 h7 h8 h9 h10 h11 hγ hε
  refine hmain.congr fun n ↦ ?_
  have hev : {ω | ∃ k ≥ n, ε < ((n + 1 : ℝ) ^ γ) *
      |smallestConvexMEstimator h_neg (-t₀) X k ω - (-m)|} =
      {ω | ∃ k ≥ n, ε < ((n + 1 : ℝ) ^ γ) * |largestConvexMEstimator h t₀ X k ω - m|} := by
    ext ω; simp only [mem_ofPred_eq]
    refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
    rw [largest_sub_eq_neg_smallest_neg, abs_neg]
  rw [hev]

/-- **Largest-minimizer almost sure polynomial convergence rate** (`Section 5`, lines 499–500 &
`Section 6`, lines 928–929): under the assumptions of Corollary 1 for `D^-`,
`((n + 1 : ℝ) ^ γ) * sup_{k ≥ n} |m̌_k - m| → 0` `P`-almost surely for every `γ < 1 / 2`. -/
theorem ae_tendsto_rpow_mul_sup_abs_largest_sub_zero
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {Q : Measure S} [IsProbabilityMeasure Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} (hm : m ∈ argminSet (criterionFun Q h t₀))
    {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddAbove (argminSet (empiricalCriterion h t₀ X k ω)))
    {a b : ℝ → ℝ} (hbdd : HasBoundedLeftDeriv Q h m a b)
    {a_plus a_minus b_plus b_minus : ℝ}
    (ha_plus : Tendsto a (𝓝[>] 0) (𝓝 a_plus)) (ha_minus : Tendsto a (𝓝[<] 0) (𝓝 a_minus))
    (hb_plus : Tendsto b (𝓝[>] 0) (𝓝 b_plus)) (hb_minus : Tendsto b (𝓝[<] 0) (𝓝 b_minus))
    {c δ : ℝ} (hlb : HasLinearLeftDerivLowerBound (criterionFun Q h t₀) m c δ)
    {γ : ℝ} (hγ : γ < 1 / 2) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) ^ γ) *
      ⨆ k : {k : ℕ // n ≤ k}, |largestConvexMEstimator h t₀ X k.1 ω - m|) atTop (𝓝 0) := by
  let h_neg : S → ℝ → ℝ := fun y t ↦ h y (-t)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    cor1_neg_hyps hmeas hcvx hint hm hemp hbdd ha_plus ha_minus hb_plus hb_minus hlb
  have hmain := ae_tendsto_rpow_mul_sup_abs_sub_zero
    h1 h2 h3 h4 hX hindep hlaw h5 h6 h7 h8 h9 h10 h11 hγ
  refine hmain.mono fun ω hω ↦ ?_
  have heq : (fun n : ℕ ↦ ((n + 1 : ℝ) ^ γ) *
      ⨆ k : {k : ℕ // n ≤ k}, |smallestConvexMEstimator h_neg (-t₀) X k.1 ω - (-m)|) =
      fun n : ℕ ↦ ((n + 1 : ℝ) ^ γ) *
        ⨆ k : {k : ℕ // n ≤ k}, |largestConvexMEstimator h t₀ X k.1 ω - m| := by
    ext n; congr 2; ext k
    rw [largest_sub_eq_neg_smallest_neg, abs_neg]
  rwa [← heq]

/-- **Largest-minimizer Corollary 2 (`(44)`, `\label{bigO}` dual)** (`Section 6`, lines 928–929):
`sup_{k ≥ n} |m̌_k - m| ≤ K (n + 1)^{-1/2} \sqrt{\log(n + 1)}` eventually `P`-a.s. -/
theorem ae_eventually_sup_abs_largest_le_sqrt_log
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {Q : Measure S} [IsProbabilityMeasure Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} (hm : m ∈ argminSet (criterionFun Q h t₀))
    {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddAbove (argminSet (empiricalCriterion h t₀ X k ω)))
    {a b : ℝ → ℝ} (hbdd : HasBoundedLeftDeriv Q h m a b)
    {a_plus a_minus b_plus b_minus : ℝ}
    (ha_plus : Tendsto a (𝓝[>] 0) (𝓝 a_plus)) (ha_minus : Tendsto a (𝓝[<] 0) (𝓝 a_minus))
    (hb_plus : Tendsto b (𝓝[>] 0) (𝓝 b_plus)) (hb_minus : Tendsto b (𝓝[<] 0) (𝓝 b_minus))
    {c δ : ℝ} (hlb : HasLinearLeftDerivLowerBound (criterionFun Q h t₀) m c δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ k ≥ n,
      |largestConvexMEstimator h t₀ X k ω - m| ≤
        K * ((n + 1 : ℝ) ^ (-(1 / 2 : ℝ))) * Real.sqrt (Real.log (n + 1)) := by
  let h_neg : S → ℝ → ℝ := fun y t ↦ h y (-t)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    cor1_neg_hyps hmeas hcvx hint hm hemp hbdd ha_plus ha_minus hb_plus hb_minus hlb
  obtain ⟨K, hK_pos, hae⟩ := ae_eventually_sup_abs_le_sqrt_log
    h1 h2 h3 h4 hX hindep hlaw h5 h6 h7 h8 h9 h10 h11
  refine ⟨K, hK_pos, hae.mono fun ω hω ↦ hω.mono fun n hn k hk ↦ ?_⟩
  rw [largest_sub_eq_neg_smallest_neg, abs_neg]
  exact hn k hk

private lemma lastExitTime_congr_abs_sub {Ω : Type*} {Z₁ Z₂ : ℕ → Ω → ℝ} {m₁ m₂ ε : ℝ}
    (habs : ∀ k ω, |Z₁ k ω - m₁| = |Z₂ k ω - m₂|) (ω : Ω) :
    lastExitTime Z₁ m₁ ε ω = lastExitTime Z₂ m₂ ε ω := by
  have hiff : ∀ N : ℕ, 1 ≤ N →
      ((N : ℕ∞) ≤ lastExitTime Z₁ m₁ ε ω ↔ (N : ℕ∞) ≤ lastExitTime Z₂ m₂ ε ω) := by
    intro N hN
    rw [coe_le_lastExitTime_iff _ _ _ _ hN, coe_le_lastExitTime_iff _ _ _ _ hN]
    simp_rw [habs]
  cases hx : lastExitTime Z₁ m₁ ε ω <;> cases hy : lastExitTime Z₂ m₂ ε ω
  · rfl
  · rename_i b
    have hbad : ((b + 1 : ℕ) : ℕ∞) ≤ lastExitTime Z₂ m₂ ε ω :=
      (hiff (b + 1) (by omega)).mp (by simp [hx])
    rw [hy, Nat.cast_le] at hbad; omega
  · rename_i a
    have hbad : ((a + 1 : ℕ) : ℕ∞) ≤ lastExitTime Z₁ m₁ ε ω :=
      (hiff (a + 1) (by omega)).mpr (by simp [hy])
    rw [hx, Nat.cast_le] at hbad; omega
  · rename_i a b
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have hbad : (b : ℕ∞) ≤ lastExitTime Z₁ m₁ ε ω :=
        (hiff b (by omega)).mpr (by simp [hy])
      rw [hx, Nat.cast_le] at hbad; omega
    · rfl
    · have hbad : (a : ℕ∞) ≤ lastExitTime Z₂ m₂ ε ω :=
        (hiff a (by omega)).mp (by simp [hx])
      rw [hy, Nat.cast_le] at hbad; omega

/-- **Largest-minimizer Corollary 3 (`(45)`, `\label{quick}` dual)** (`Section 6`, lines 928–929):
Strassen `r`-quick convergence of `m̌_n` to `m` for every `r > 0`. -/
theorem convergesRQuickly_largestConvexMEstimator_of_unique_argmin
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {Q : Measure S} [IsProbabilityMeasure Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} (huniq : argminSet (criterionFun Q h t₀) = {m})
    {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddAbove (argminSet (empiricalCriterion h t₀ X k ω)))
    {a b : ℝ → ℝ} (hbdd : HasBoundedLeftDeriv Q h m a b)
    {r : ℝ} (hr : 0 < r) :
    ConvergesRQuickly P r (largestConvexMEstimator h t₀ X) m := by
  let h_neg : S → ℝ → ℝ := fun y t ↦ h y (-t)
  have huniq_neg : argminSet (criterionFun Q h_neg (-t₀)) = {-m} := by
    rw [argminSet_criterionFun_neg_arg, huniq, Set.neg_singleton]
  have hmain := convergesRQuickly_of_unique_argmin
    (fun t ↦ hmeas (-t)) (fun y ↦ convexOn_neg_arg (hcvx y))
    (hasIntegrableOneSidedDerivs_neg_arg hcvx hint) huniq_neg hX hindep hlaw
    (hemp_neg_arg hemp) (hasBoundedRightDeriv_neg_arg hcvx hbdd) hr
  rw [convergesRQuickly_def]
  intro ε hε
  have hL : ∀ ω, lastExitTime (largestConvexMEstimator h t₀ X) m ε ω =
      lastExitTime (smallestConvexMEstimator h_neg (-t₀) X) (-m) ε ω := fun ω ↦
    lastExitTime_congr_abs_sub (fun k ω ↦ by
      rw [largest_sub_eq_neg_smallest_neg, abs_neg]) ω
  simp_rw [hL]
  exact (convergesRQuickly_def _ _ _ _).mp hmain ε hε

private lemma scaled_rightDeriv_neg_tendsto {S : Type*} [MeasurableSpace S]
    {Q : Measure S} {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} {a_seq : ℕ → ℝ} {δ : ℝ → EReal}
    (hδ : ∀ x : ℝ, Tendsto (fun n : ℕ ↦
      ((Real.sqrt (n : ℝ) * leftDeriv (criterionFun Q h t₀) (m + x / a_seq n) : ℝ) : EReal))
      atTop (𝓝 (δ x))) (y : ℝ) :
    Tendsto (fun n : ℕ ↦ ((Real.sqrt (n : ℝ) *
      rightDeriv (criterionFun Q (fun s t ↦ h s (-t)) (-t₀)) (-m + y / a_seq n) : ℝ) : EReal))
      atTop (𝓝 (-δ (-y))) := by
  have hM_cvx := convexOn_criterionFun Q h hmeas hcvx hint t₀
  have hcrit_eq : criterionFun Q (fun s t ↦ h s (-t)) (-t₀) =
      fun t ↦ criterionFun Q h t₀ (-t) := by
    ext t; simp [criterionFun_def]
  have heq : (fun n : ℕ ↦ ((Real.sqrt (n : ℝ) *
      rightDeriv (criterionFun Q (fun s t ↦ h s (-t)) (-t₀)) (-m + y / a_seq n) : ℝ) : EReal)) =
      fun n : ℕ ↦ -((Real.sqrt (n : ℝ) *
        leftDeriv (criterionFun Q h t₀) (m + (-y) / a_seq n) : ℝ) : EReal) := by
    ext n
    rw [hcrit_eq, rightDeriv_neg_fun hM_cvx,
      show -(-m + y / a_seq n) = m + (-y) / a_seq n by ring, mul_neg, EReal.coe_neg]
  rw [heq]
  exact (hδ (-y)).neg

private lemma neg_tail_ite_eq (z : EReal) (α β : ℝ) :
    (if -z = ⊤ ∨ -z = ⊥ ∨ (-α = -β ∧ -z ≠ 0) then (0 : ℝ)
      else if -α = -β then 1
      else Real.exp (-2 * (-α - -β) ^ (-2 : ℝ) * (-z).toReal ^ 2)) =
      if z = ⊤ ∨ z = ⊥ ∨ (β = α ∧ z ≠ 0) then 0
      else if β = α then 1
      else Real.exp (-2 * (β - α) ^ (-2 : ℝ) * z.toReal ^ 2) := by
  cases z using EReal.rec with
  | bot => simp
  | coe r =>
    have hwidth : (-α = -β) ↔ (β = α) := neg_inj.trans eq_comm
    have hz0 : (((-r : ℝ) : EReal) ≠ 0) ↔ ((r : EReal) ≠ 0) := by
      simp [EReal.coe_eq_zero]
    simp only [← EReal.coe_neg, EReal.coe_ne_top, EReal.coe_ne_bot, false_or,
      EReal.toReal_coe, neg_sq, hwidth, hz0]
    split_ifs
    · rfl
    · rfl
    · congr 3; ring_nf
  | top => simp

/-- **Largest-minimizer Corollary 4(1) (`\label{atb}` dual)** (`Section 6`, lines 928–929):
asymptotic upper-tail bound for `a_n sup_{k ≥ n} (m̌_k - m)` with `δ : ℝ → EReal`. -/
theorem limsup_sup_largest_tail_bound_of_scaled_leftDeriv
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {Q : Measure S} [IsProbabilityMeasure Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} (hm : m ∈ argminSet (criterionFun Q h t₀))
    {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddAbove (argminSet (empiricalCriterion h t₀ X k ω)))
    {a b : ℝ → ℝ} (hbdd : HasBoundedLeftDeriv Q h m a b)
    {a_seq : ℕ → ℝ} (ha_pos : ∀ n, 0 < a_seq n) (ha_top : Tendsto a_seq atTop atTop)
    {δ : ℝ → EReal} (hδ : ∀ x : ℝ, Tendsto (fun n : ℕ ↦
      ((Real.sqrt (n : ℝ) * leftDeriv (criterionFun Q h t₀) (m + x / a_seq n) : ℝ) : EReal))
      atTop (𝓝 (δ x)))
    {α_plus β_plus : ℝ}
    (ha_plus : Tendsto a (𝓝[>] 0) (𝓝 α_plus)) (hb_plus : Tendsto b (𝓝[>] 0) (𝓝 β_plus))
    {x : ℝ} (hx : 0 < x) :
    limsup (fun n : ℕ ↦
      P.real {ω | ∃ k ≥ n, x < a_seq n * (largestConvexMEstimator h t₀ X k ω - m)}) atTop ≤
      if δ x = ⊤ ∨ δ x = ⊥ ∨ (β_plus = α_plus ∧ δ x ≠ 0) then 0
      else if β_plus = α_plus then 1
      else Real.exp (-2 * (β_plus - α_plus) ^ (-2 : ℝ) * (δ x).toReal ^ 2) := by
  let h_neg : S → ℝ → ℝ := fun y t ↦ h y (-t)
  have hm_neg : -m ∈ argminSet (criterionFun Q h_neg (-t₀)) :=
    (argminSet_criterionFun_neg_arg Q h t₀).symm ▸ Set.neg_mem_neg.mpr hm
  have hmain := limsup_inf_tail_bound_of_scaled_rightDeriv
    (fun t ↦ hmeas (-t)) (fun y ↦ convexOn_neg_arg (hcvx y))
    (hasIntegrableOneSidedDerivs_neg_arg hcvx hint) hm_neg hX hindep hlaw
    (hemp_neg_arg hemp) (hasBoundedRightDeriv_neg_arg hcvx hbdd) ha_pos ha_top
    (scaled_rightDeriv_neg_tendsto hmeas hcvx hint hδ)
    (tendsto_neg_comp_nhdsGT hb_plus) (tendsto_neg_comp_nhdsGT ha_plus) (neg_lt_zero.mpr hx)
  have hev : (fun n : ℕ ↦
      P.real {ω | ∃ k ≥ n, x < a_seq n * (largestConvexMEstimator h t₀ X k ω - m)}) =
      fun n : ℕ ↦
        P.real {ω | ∃ k ≥ n, a_seq n * (smallestConvexMEstimator h_neg (-t₀) X k ω - (-m)) < -x} :=
    funext fun n ↦ congrArg P.real (by
      ext ω; simp only [mem_ofPred_eq]
      refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
      rw [largest_sub_eq_neg_smallest_neg, mul_neg]; constructor <;> intro h <;> linarith)
  rw [hev]
  refine hmain.trans_eq ?_
  rw [neg_neg]
  exact neg_tail_ite_eq (δ x) α_plus β_plus

/-- **Largest-minimizer Corollary 4(2) (`\label{atb}` dual)** (`Section 6`, lines 928–929):
asymptotic lower-tail bound for `a_n inf_{k ≥ n} (m̌_k - m)` with `δ : ℝ → EReal`. -/
theorem limsup_inf_largest_tail_bound_of_scaled_leftDeriv
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {Q : Measure S} [IsProbabilityMeasure Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} (hm : m ∈ argminSet (criterionFun Q h t₀))
    {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddAbove (argminSet (empiricalCriterion h t₀ X k ω)))
    {a b : ℝ → ℝ} (hbdd : HasBoundedLeftDeriv Q h m a b)
    {a_seq : ℕ → ℝ} (ha_pos : ∀ n, 0 < a_seq n) (ha_top : Tendsto a_seq atTop atTop)
    {δ : ℝ → EReal} (hδ : ∀ x : ℝ, Tendsto (fun n : ℕ ↦
      ((Real.sqrt (n : ℝ) * leftDeriv (criterionFun Q h t₀) (m + x / a_seq n) : ℝ) : EReal))
      atTop (𝓝 (δ x)))
    {α_minus β_minus : ℝ}
    (ha_minus : Tendsto a (𝓝[<] 0) (𝓝 α_minus)) (hb_minus : Tendsto b (𝓝[<] 0) (𝓝 β_minus))
    {x : ℝ} (hx : x < 0) :
    limsup (fun n : ℕ ↦
      P.real {ω | ∃ k ≥ n, a_seq n * (largestConvexMEstimator h t₀ X k ω - m) < x}) atTop ≤
      if δ x = ⊤ ∨ δ x = ⊥ ∨ (β_minus = α_minus ∧ δ x ≠ 0) then 0
      else if β_minus = α_minus then 1
      else Real.exp (-2 * (β_minus - α_minus) ^ (-2 : ℝ) * (δ x).toReal ^ 2) := by
  let h_neg : S → ℝ → ℝ := fun y t ↦ h y (-t)
  have hm_neg : -m ∈ argminSet (criterionFun Q h_neg (-t₀)) :=
    (argminSet_criterionFun_neg_arg Q h t₀).symm ▸ Set.neg_mem_neg.mpr hm
  have hmain := limsup_sup_tail_bound_of_scaled_rightDeriv
    (fun t ↦ hmeas (-t)) (fun y ↦ convexOn_neg_arg (hcvx y))
    (hasIntegrableOneSidedDerivs_neg_arg hcvx hint) hm_neg hX hindep hlaw
    (hemp_neg_arg hemp) (hasBoundedRightDeriv_neg_arg hcvx hbdd) ha_pos ha_top
    (scaled_rightDeriv_neg_tendsto hmeas hcvx hint hδ)
    (tendsto_neg_comp_nhdsLT hb_minus) (tendsto_neg_comp_nhdsLT ha_minus) (neg_pos.mpr hx)
  have hev : (fun n : ℕ ↦
      P.real {ω | ∃ k ≥ n, a_seq n * (largestConvexMEstimator h t₀ X k ω - m) < x}) =
      fun n : ℕ ↦
        P.real {ω | ∃ k ≥ n, -x < a_seq n * (smallestConvexMEstimator h_neg (-t₀) X k ω - (-m))} :=
    funext fun n ↦ congrArg P.real (by
      ext ω; simp only [mem_ofPred_eq]
      refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
      rw [largest_sub_eq_neg_smallest_neg, mul_neg]; constructor <;> intro h <;> linarith)
  rw [hev]
  refine hmain.trans_eq ?_
  rw [neg_neg]
  exact neg_tail_ite_eq (δ x) α_minus β_minus

/-- **Largest-minimizer Corollary 4(3) (`\label{atb}` dual)** (`Section 6`, lines 928–929):
asymptotic two-sided tail bound for `a_n sup_{k ≥ n} |m̌_k - m|` with `δ : ℝ → EReal`. -/
theorem limsup_sup_abs_largest_tail_bound_of_scaled_leftDeriv
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {Q : Measure S} [IsProbabilityMeasure Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} (hm : m ∈ argminSet (criterionFun Q h t₀))
    {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddAbove (argminSet (empiricalCriterion h t₀ X k ω)))
    {a b : ℝ → ℝ} (hbdd : HasBoundedLeftDeriv Q h m a b)
    {a_seq : ℕ → ℝ} (ha_pos : ∀ n, 0 < a_seq n) (ha_top : Tendsto a_seq atTop atTop)
    {δ : ℝ → EReal} (hδ : ∀ x : ℝ, Tendsto (fun n : ℕ ↦
      ((Real.sqrt (n : ℝ) * leftDeriv (criterionFun Q h t₀) (m + x / a_seq n) : ℝ) : EReal))
      atTop (𝓝 (δ x)))
    {α_plus β_plus α_minus β_minus : ℝ}
    (ha_plus : Tendsto a (𝓝[>] 0) (𝓝 α_plus)) (hb_plus : Tendsto b (𝓝[>] 0) (𝓝 β_plus))
    (ha_minus : Tendsto a (𝓝[<] 0) (𝓝 α_minus)) (hb_minus : Tendsto b (𝓝[<] 0) (𝓝 β_minus))
    {x : ℝ} (hx : 0 < x) :
    let Δ : EReal := min (δ x) (-δ (-x))
    limsup (fun n : ℕ ↦
      P.real {ω | ∃ k ≥ n, x < a_seq n * |largestConvexMEstimator h t₀ X k ω - m|}) atTop ≤
      if Δ = ⊤ ∨ Δ = ⊥ ∨ (max (β_plus - α_plus) (β_minus - α_minus) = 0 ∧ Δ ≠ 0) then 0
      else if max (β_plus - α_plus) (β_minus - α_minus) = 0 then 2
      else 2 * Real.exp (-2 * (max (β_plus - α_plus) (β_minus - α_minus)) ^ (-2 : ℝ) *
        Δ.toReal ^ 2) := by
  dsimp only
  let h_neg : S → ℝ → ℝ := fun y t ↦ h y (-t)
  let δ_neg : ℝ → EReal := fun y ↦ -δ (-y)
  have hm_neg : -m ∈ argminSet (criterionFun Q h_neg (-t₀)) :=
    (argminSet_criterionFun_neg_arg Q h t₀).symm ▸ Set.neg_mem_neg.mpr hm
  have hmain := limsup_sup_abs_tail_bound_of_scaled_rightDeriv
    (fun t ↦ hmeas (-t)) (fun y ↦ convexOn_neg_arg (hcvx y))
    (hasIntegrableOneSidedDerivs_neg_arg hcvx hint) hm_neg hX hindep hlaw
    (hemp_neg_arg hemp) (hasBoundedRightDeriv_neg_arg hcvx hbdd) ha_pos ha_top
    (scaled_rightDeriv_neg_tendsto hmeas hcvx hint hδ)
    (tendsto_neg_comp_nhdsLT hb_minus) (tendsto_neg_comp_nhdsLT ha_minus)
    (tendsto_neg_comp_nhdsGT hb_plus) (tendsto_neg_comp_nhdsGT ha_plus) hx
  dsimp only at hmain
  have hev : (fun n : ℕ ↦
      P.real {ω | ∃ k ≥ n, x < a_seq n * |largestConvexMEstimator h t₀ X k ω - m|}) =
      fun n : ℕ ↦
        P.real {ω | ∃ k ≥ n, x < a_seq n * |smallestConvexMEstimator h_neg (-t₀) X k ω - (-m)|} :=
    funext fun n ↦ congrArg P.real (by
      ext ω; simp only [mem_ofPred_eq]
      refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
      rw [largest_sub_eq_neg_smallest_neg, abs_neg])
  have hΔ_eq : min (δ_neg x) (-δ_neg (-x)) = min (δ x) (-δ (-x)) := by
    simp only [δ_neg, neg_neg, min_comm]
  have hτ_eq : max (-α_minus - -β_minus) (-α_plus - -β_plus) =
      max (β_plus - α_plus) (β_minus - α_minus) := by
    rw [max_comm]; congr 1 <;> ring
  rw [hev]
  refine hmain.trans_eq ?_
  rw [hΔ_eq, hτ_eq]

private lemma cor4_neg_hyps
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {Q : Measure S} {P : Measure Ω}
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} (hm : m ∈ argminSet (criterionFun Q h t₀))
    {X : ℕ → Ω → S}
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddAbove (argminSet (empiricalCriterion h t₀ X k ω)))
    {a b : ℝ → ℝ} (hbdd : HasBoundedLeftDeriv Q h m a b)
    {a_seq : ℕ → ℝ} {δ : ℝ → EReal}
    (hδ : ∀ x : ℝ, Tendsto (fun n : ℕ ↦
      ((Real.sqrt (n : ℝ) * leftDeriv (criterionFun Q h t₀) (m + x / a_seq n) : ℝ) : EReal))
      atTop (𝓝 (δ x)))
    {α_plus β_plus α_minus β_minus : ℝ}
    (ha_plus : Tendsto a (𝓝[>] 0) (𝓝 α_plus)) (hb_plus : Tendsto b (𝓝[>] 0) (𝓝 β_plus))
    (ha_minus : Tendsto a (𝓝[<] 0) (𝓝 α_minus)) (hb_minus : Tendsto b (𝓝[<] 0) (𝓝 β_minus))
    (hδ_top : Tendsto δ atTop (𝓝 ⊤)) (hδ_bot : Tendsto δ atBot (𝓝 ⊥)) :
    let h_neg : S → ℝ → ℝ := fun y t ↦ h y (-t)
    let δ_neg : ℝ → EReal := fun y ↦ -δ (-y)
    (∀ t, Measurable (fun s ↦ h_neg s t)) ∧
    (∀ s, ConvexOn ℝ univ (h_neg s)) ∧
    HasIntegrableOneSidedDerivs Q h_neg ∧
    (-m ∈ argminSet (criterionFun Q h_neg (-t₀))) ∧
    (∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h_neg (-t₀) X k ω)).Nonempty ∧
        BddBelow (argminSet (empiricalCriterion h_neg (-t₀) X k ω))) ∧
    HasBoundedRightDeriv Q h_neg (-m) (fun u ↦ -b (-u)) (fun u ↦ -a (-u)) ∧
    (∀ y : ℝ, Tendsto (fun n : ℕ ↦
      ((Real.sqrt (n : ℝ) * rightDeriv (criterionFun Q h_neg (-t₀)) (-m +
        y / a_seq n) : ℝ) : EReal))
      atTop (𝓝 (δ_neg y))) ∧
    Tendsto (fun u : ℝ ↦ -b (-u)) (𝓝[>] 0) (𝓝 (-β_minus)) ∧
    Tendsto (fun u : ℝ ↦ -a (-u)) (𝓝[>] 0) (𝓝 (-α_minus)) ∧
    Tendsto (fun u : ℝ ↦ -b (-u)) (𝓝[<] 0) (𝓝 (-β_plus)) ∧
    Tendsto (fun u : ℝ ↦ -a (-u)) (𝓝[<] 0) (𝓝 (-α_plus)) ∧
    Tendsto δ_neg atTop (𝓝 ⊤) ∧
    Tendsto δ_neg atBot (𝓝 ⊥) := by
  refine ⟨fun t ↦ hmeas (-t), fun y ↦ convexOn_neg_arg (hcvx y),
    hasIntegrableOneSidedDerivs_neg_arg hcvx hint,
    (argminSet_criterionFun_neg_arg Q h t₀).symm ▸ Set.neg_mem_neg.mpr hm,
    hemp_neg_arg hemp, hasBoundedRightDeriv_neg_arg hcvx hbdd,
    scaled_rightDeriv_neg_tendsto hmeas hcvx hint hδ,
    tendsto_neg_comp_nhdsLT hb_minus, tendsto_neg_comp_nhdsLT ha_minus,
    tendsto_neg_comp_nhdsGT hb_plus, tendsto_neg_comp_nhdsGT ha_plus, ?_, ?_⟩
  · have heq : (𝓝 (⊤ : EReal)) = 𝓝 (-⊥) := by simp
    rw [heq]
    exact (hδ_bot.comp tendsto_neg_atTop_atBot).neg
  · have heq : (𝓝 (⊥ : EReal)) = 𝓝 (-⊤) := by simp
    rw [heq]
    exact (hδ_top.comp tendsto_neg_atBot_atTop).neg

/-- **Largest-minimizer Remark `\label{conj}`** (`Section 6`, lines 928–929): tightness
`lim_{x → ∞} limsup_{n → ∞} P(a_n sup_{k ≥ n} |m̌_k - m| > x) = 0` under `δ(±∞) = ±∞`. -/
theorem tight_sup_abs_largest_of_tendsto_atTop
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {Q : Measure S} [IsProbabilityMeasure Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} (hm : m ∈ argminSet (criterionFun Q h t₀))
    {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddAbove (argminSet (empiricalCriterion h t₀ X k ω)))
    {a b : ℝ → ℝ} (hbdd : HasBoundedLeftDeriv Q h m a b)
    {a_seq : ℕ → ℝ} (ha_pos : ∀ n, 0 < a_seq n) (ha_top : Tendsto a_seq atTop atTop)
    {δ : ℝ → EReal} (hδ : ∀ x : ℝ, Tendsto (fun n : ℕ ↦
      ((Real.sqrt (n : ℝ) * leftDeriv (criterionFun Q h t₀) (m + x / a_seq n) : ℝ) : EReal))
      atTop (𝓝 (δ x)))
    {α_plus β_plus α_minus β_minus : ℝ}
    (ha_plus : Tendsto a (𝓝[>] 0) (𝓝 α_plus)) (hb_plus : Tendsto b (𝓝[>] 0) (𝓝 β_plus))
    (ha_minus : Tendsto a (𝓝[<] 0) (𝓝 α_minus)) (hb_minus : Tendsto b (𝓝[<] 0) (𝓝 β_minus))
    (hδ_top : Tendsto δ atTop (𝓝 ⊤)) (hδ_bot : Tendsto δ atBot (𝓝 ⊥)) :
    Tendsto (fun x : ℝ ↦ limsup (fun n : ℕ ↦
      P.real {ω | ∃ k ≥ n, x < a_seq n * |largestConvexMEstimator h t₀ X k ω - m|}) atTop)
      atTop (𝓝 0) := by
  let h_neg : S → ℝ → ℝ := fun y t ↦ h y (-t)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
    cor4_neg_hyps hmeas hcvx hint hm hemp hbdd hδ ha_plus hb_plus ha_minus hb_minus hδ_top hδ_bot
  have hmain := tight_sup_abs_of_tendsto_atTop
    h1 h2 h3 h4 hX hindep hlaw h5 h6 ha_pos ha_top h7 h8 h9 h10 h11 h12 h13
  refine hmain.congr fun x ↦ ?_
  congr 1; ext n; congr 1; ext ω; simp only [mem_ofPred_eq]
  refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
  rw [largest_sub_eq_neg_smallest_neg, abs_neg]

/-- **Largest-minimizer Remark `\label{conj}` (two-sided tightness)** (`Section 5`, lines 611–615
& `Section 6`, lines 928–929): under the same assumptions as
`tight_sup_abs_largest_of_tendsto_atTop`, both `a_n sup_{k ≥ n} (m̌_k - m)` and
`a_n inf_{k ≥ n} (m̌_k - m)` are two-sided tight (vanishing upper and lower tail `limsup`s as
`x → ∞`). -/
theorem tight_sup_and_inf_largest_of_tendsto_atTop
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {Q : Measure S} [IsProbabilityMeasure Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} (hm : m ∈ argminSet (criterionFun Q h t₀))
    {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddAbove (argminSet (empiricalCriterion h t₀ X k ω)))
    {a b : ℝ → ℝ} (hbdd : HasBoundedLeftDeriv Q h m a b)
    {a_seq : ℕ → ℝ} (ha_pos : ∀ n, 0 < a_seq n) (ha_top : Tendsto a_seq atTop atTop)
    {δ : ℝ → EReal} (hδ : ∀ x : ℝ, Tendsto (fun n : ℕ ↦
      ((Real.sqrt (n : ℝ) * leftDeriv (criterionFun Q h t₀) (m + x / a_seq n) : ℝ) : EReal))
      atTop (𝓝 (δ x)))
    {α_plus β_plus α_minus β_minus : ℝ}
    (ha_plus : Tendsto a (𝓝[>] 0) (𝓝 α_plus)) (hb_plus : Tendsto b (𝓝[>] 0) (𝓝 β_plus))
    (ha_minus : Tendsto a (𝓝[<] 0) (𝓝 α_minus)) (hb_minus : Tendsto b (𝓝[<] 0) (𝓝 β_minus))
    (hδ_top : Tendsto δ atTop (𝓝 ⊤)) (hδ_bot : Tendsto δ atBot (𝓝 ⊥)) :
    Tendsto (fun x : ℝ ↦ limsup (fun n : ℕ ↦
      P.real {ω | (∃ k ≥ n, x < a_seq n * (largestConvexMEstimator h t₀ X k ω - m)) ∨
        (∀ k ≥ n, a_seq n * (largestConvexMEstimator h t₀ X k ω - m) < -x)}) atTop)
      atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ ↦ limsup (fun n : ℕ ↦
      P.real {ω | (∃ k ≥ n, a_seq n * (largestConvexMEstimator h t₀ X k ω - m) < -x) ∨
        (∀ k ≥ n, x < a_seq n * (largestConvexMEstimator h t₀ X k ω - m))}) atTop)
      atTop (𝓝 0) := by
  let h_neg : S → ℝ → ℝ := fun y t ↦ h y (-t)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
    cor4_neg_hyps hmeas hcvx hint hm hemp hbdd hδ ha_plus hb_plus ha_minus hb_minus hδ_top hδ_bot
  obtain ⟨hmain_sup, hmain_inf⟩ := tight_sup_and_inf_of_tendsto_atTop
    h1 h2 h3 h4 hX hindep hlaw h5 h6 ha_pos ha_top h7 h8 h9 h10 h11 h12 h13
  refine ⟨hmain_inf.congr fun x ↦ ?_, hmain_sup.congr fun x ↦ ?_⟩
  · congr 1; ext n; congr 1; ext ω; simp only [mem_ofPred_eq]
    refine or_congr (exists_congr fun k ↦ and_congr_right fun _ ↦ ?_)
      (forall_congr' fun k ↦ imp_congr_right fun _ ↦ ?_)
    · rw [largest_sub_eq_neg_smallest_neg, mul_neg]; constructor <;> intro h <;> linarith
    · rw [largest_sub_eq_neg_smallest_neg, mul_neg]; constructor <;> intro h <;> linarith
  · congr 1; ext n; congr 1; ext ω; simp only [mem_ofPred_eq]
    refine or_congr (exists_congr fun k ↦ and_congr_right fun _ ↦ ?_)
      (forall_congr' fun k ↦ imp_congr_right fun _ ↦ ?_)
    · rw [largest_sub_eq_neg_smallest_neg, mul_neg]; constructor <;> intro h <;> linarith
    · rw [largest_sub_eq_neg_smallest_neg, mul_neg]; constructor <;> intro h <;> linarith

end ConvergenceRateDuals

/-! ### 5. Section 5 primitive-loss dual: Lemma 1 (`\label{pivot}`, `(48)`, `(50)`–`(53)`) -/

section PrimitiveLossDual

/-- **Left-derivative Lemma 1 (general constant `κ ∈ (0, 1)`)** (`Section 5`,
`(48)`, `(50)`–`(53)`, lines 688–695 & `Section 6`, lines 928–929): if `φ` is everywhere
differentiable with `0 < φ'(u) ≤ C`, `D^- M(m) = 0` for `v = v_φ`, and `0 < κ < 1`, then
`HasLinearLeftDerivLowerBound (shiftCriterion Q (primitiveLoss φ)) m c δ` holds for
`c = κ ∫ φ'(m - s) Q(ds) > 0` and some `δ > 0`. -/
theorem exists_linearLeftDerivLowerBound_of_hasDerivAt_lt_one
    {Q : Measure ℝ} [IsProbabilityMeasure Q] {φ : ℝ → ℝ}
    (hdiff : Differentiable ℝ φ)
    (hderiv_pos : ∀ u : ℝ, 0 < deriv φ u) (hbdd_deriv : ∃ C : ℝ, ∀ u : ℝ, deriv φ u ≤ C)
    (hint : HasIntegrableOneSidedDerivs Q (fun x u ↦ primitiveLoss φ (u - x)))
    {m : ℝ} (hm0 : leftDeriv (shiftCriterion Q (primitiveLoss φ)) m = 0)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    ∃ δ : ℝ, 0 < δ ∧
      HasLinearLeftDerivLowerBound (shiftCriterion Q (primitiveLoss φ)) m
        (κ * ∫ s, deriv φ (m - s) ∂Q) δ ∧
      0 < κ * ∫ s, deriv φ (m - s) ∂Q := by
  have hφ : Monotone φ := monotone_of_deriv_nonneg hdiff fun u ↦ (hderiv_pos u).le
  have hv_cvx : ConvexOn ℝ univ (primitiveLoss φ) := convexOn_primitiveLoss hφ
  have hlr_eq : ∀ t : ℝ,
      leftDeriv (shiftCriterion Q (primitiveLoss φ)) t =
        rightDeriv (shiftCriterion Q (primitiveLoss φ)) t := by
    intro t
    rw [leftDeriv_shiftCriterion hv_cvx hint t, rightDeriv_shiftCriterion hv_cvx hint t]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    have hpt := rightDeriv_primitiveLoss_eq_of_continuousAt hφ
      (hdiff.continuous.continuousAt (x := t - s))
    dsimp only
    rw [hpt.2.1, hpt.2.2]
  obtain ⟨δ, hδ_pos, hlb_right, hc_pos'⟩ :=
    exists_linearRightDerivLowerBound_of_hasDerivAt_lt_one hdiff hderiv_pos hbdd_deriv hint
      ((hlr_eq m).symm.trans hm0) hκ0 hκ1
  obtain ⟨hc_pos, _, hbound⟩ := (hasLinearRightDerivLowerBound_def _ _ _ _).mp hlb_right
  refine ⟨δ, hδ_pos, (hasLinearLeftDerivLowerBound_def _ _ _ _).mpr
    ⟨hc_pos, hδ_pos, fun x hx ↦ ?_⟩, hc_pos'⟩
  rw [hlr_eq (m + x)]
  exact hbound x hx

/-- **Left-derivative Lemma 1** (`Section 5`, `(48)`, `(50)`–`(53)`, line 688 &
`Section 6`, lines 928–929): if `φ` is everywhere differentiable with `0 < φ'(u) ≤ C` and
`D^- M(m) = 0` for `v = v_φ`, then
`HasLinearLeftDerivLowerBound (shiftCriterion Q (primitiveLoss φ)) m c δ` holds for
`c = (1 / 2) ∫ φ'(m - s) Q(ds) > 0` and some `δ > 0`. -/
theorem exists_linearLeftDerivLowerBound_of_hasDerivAt
    {Q : Measure ℝ} [IsProbabilityMeasure Q] {φ : ℝ → ℝ}
    (hdiff : Differentiable ℝ φ)
    (hderiv_pos : ∀ u : ℝ, 0 < deriv φ u) (hbdd_deriv : ∃ C : ℝ, ∀ u : ℝ, deriv φ u ≤ C)
    (hint : HasIntegrableOneSidedDerivs Q (fun x u ↦ primitiveLoss φ (u - x)))
    {m : ℝ} (hm0 : leftDeriv (shiftCriterion Q (primitiveLoss φ)) m = 0) :
    ∃ δ : ℝ, 0 < δ ∧
      HasLinearLeftDerivLowerBound (shiftCriterion Q (primitiveLoss φ)) m
        ((1 / 2 : ℝ) * ∫ s, deriv φ (m - s) ∂Q) δ ∧
      0 < (1 / 2 : ℝ) * ∫ s, deriv φ (m - s) ∂Q :=
  exists_linearLeftDerivLowerBound_of_hasDerivAt_lt_one
    hdiff hderiv_pos hbdd_deriv hint hm0 (by norm_num) (by norm_num)

end PrimitiveLossDual

end Papers.arxiv_2311_17623
