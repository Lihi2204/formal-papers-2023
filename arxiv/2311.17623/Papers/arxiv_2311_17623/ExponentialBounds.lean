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

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Moments.MGFAnalytic
public import Papers.arxiv_2311_17623.Basic
public import Papers.arxiv_2311_17623.ReverseMartingale
public import TauCeti.Probability.Cdf

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Martingale.OptionalStopping

/-!
# Exponential Supremal Tail Bounds for Convex M-Estimators

This module formalizes Section 2 of Ferger (`arXiv:2311.17623v1`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Bounded right-derivative regime (`Theorem 1`, `(7)`–`(9)`)**: finite-sample
   exponential inequalities for `P.real {ω | ∃ k ≥ n, x < m̂_k - m}`,
   `P.real {ω | ∃ k ≥ n, m̂_k - m < -x}`, and `P.real {ω | ∃ k ≥ n, x < |m̂_k - m|}`, together
   with strict positivity of `d(x)` when `m` is the unique minimizer.
2. **Local MGF / Cramér–Chernoff extension (`(22)`, `(24)`–`(26)`)**: exponential supremal
   tail decay when `D^+ h(X_1, m + x)` has finite moment generating function in a neighborhood of
   `0`.

## Main declarations

* `Papers.arxiv_2311_17623.HasBoundedRightDeriv`: boundedness condition `(5)` on
  `D^+ h(X_i, m+x)`.
* `Papers.arxiv_2311_17623.min_rightDeriv_pos_of_unique_argmin`: strict positivity of `d(x)`
  when `argminSet M = {m}`.
* `Papers.arxiv_2311_17623.sup_smallestConvexMEstimator_sub_tail_bound`,
  `Papers.arxiv_2311_17623.inf_smallestConvexMEstimator_sub_tail_bound`,
  `Papers.arxiv_2311_17623.sup_abs_smallestConvexMEstimator_sub_tail_bound`:
  Theorem 1 (`(7)`–`(9)`).
* `Papers.arxiv_2311_17623.sup_and_inf_tail_bound_of_mgf`,
  `Papers.arxiv_2311_17623.sup_abs_tail_bound_of_mgf`: Cramér–Chernoff one-sided and two-sided
  exponential tail bounds under local MGF finiteness (`(22)`, `(24)`–`(26)`).

## Source correspondence

* `supremal.tex`, Section 2.

## Formalization notes

* `supremal.tex`, line 342 (`\label{moment}`, `(22)`) and line 346: the text writes
  `D^+ M(X_1, m + x)` for `D^+ h(X_1, m + x)` and states finiteness for `θ ∈ (0, θ₀)`, which is
  insufficient for finiteness of moments or the two-sided tail bound `(25)`–`(26)`. Repaired
  to `θ ∈ (-θ₀, θ₀)` in `sup_abs_tail_bound_of_mgf` (counterexample
  `counterexample_remark_moment_one_sided` in `HeavyTailErrata.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2311_17623

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Section 2: Exponential supremal tail bounds (`Theorem 1`) -/

section ExponentialTailBounds

/-- Boundedness condition `(5)` on the right derivative `D^+ h(X_i, m + x)` for `x ≠ 0` with
explicit lower and upper bound functions `a, b : ℝ → ℝ`. -/
def HasBoundedRightDeriv {S : Type*} [MeasurableSpace S] (Q : Measure S)
    (h : S → ℝ → ℝ) (m : ℝ) (a b : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, x ≠ 0 → a x < b x ∧ ∀ᵐ s ∂Q, rightDeriv (h s) (m + x) ∈ Set.Icc (a x) (b x)

/-- Definitional unfolding of `HasBoundedRightDeriv`. -/
theorem hasBoundedRightDeriv_def {S : Type*} [MeasurableSpace S] (Q : Measure S)
    (h : S → ℝ → ℝ) (m : ℝ) (a b : ℝ → ℝ) :
    HasBoundedRightDeriv Q h m a b =
      ∀ x : ℝ, x ≠ 0 → a x < b x ∧ ∀ᵐ s ∂Q, rightDeriv (h s) (m + x) ∈ Set.Icc (a x) (b x) :=
  rfl

/-- For any minimizer `m` of a convex function `f : ℝ → ℝ` and any `x > 0`, `D^+ f(m + x) ≥ 0`. -/
theorem rightDeriv_add_pos_nonneg {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    {m : ℝ} (hm : m ∈ argminSet f) {x : ℝ} (hx : 0 < x) :
    0 ≤ rightDeriv f (m + x) :=
  ((mem_argminSet_iff_deriv hf m).mp hm).2.trans (monotone_rightDeriv hf (by linarith))

/-- For any minimizer `m` of a convex function `f : ℝ → ℝ` and any `x > 0`,
`-D^+ f(m - x) ≥ 0`. -/
theorem neg_rightDeriv_sub_nonneg {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    {m : ℝ} (hm : m ∈ argminSet f) {x : ℝ} (hx : 0 < x) :
    0 ≤ -rightDeriv f (m - x) := by
  have h1 : rightDeriv f (m - x) ≤ leftDeriv f m := rightDeriv_le_leftDeriv_of_lt hf (by linarith)
  have h2 : leftDeriv f m ≤ 0 := ((mem_argminSet_iff_deriv hf m).mp hm).1
  linarith

/-- If `m` is the unique minimizer of a convex function `f : ℝ → ℝ`, then for every `x > 0`
both `D^+ f(m + x) > 0` and `-D^+ f(m - x) > 0`, so
`d(x) = min (D^+ f(m + x)) (-D^+ f(m - x)) > 0`. -/
theorem min_rightDeriv_pos_of_unique_argmin {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    {m : ℝ} (huniq : argminSet f = {m}) {x : ℝ} (hx : 0 < x) :
    0 < min (rightDeriv f (m + x)) (-rightDeriv f (m - x)) := by
  have hm : m ∈ argminSet f := huniq ▸ mem_singleton m
  have hm_deriv := (mem_argminSet_iff_deriv hf m).mp hm
  refine lt_min ?_ ?_
  · refine lt_of_le_of_ne (rightDeriv_add_pos_nonneg hf hm hx) ?_
    intro hzero
    set z : ℝ := m + x / 2
    have hmz : m < z := by dsimp [z]; linarith
    have hzx : z < m + x := by dsimp [z]; linarith
    have hld_le : leftDeriv f z ≤ 0 :=
      (leftDeriv_le_rightDeriv hf z).trans ((monotone_rightDeriv hf hzx.le).trans hzero.symm.le)
    have hrd_ge : 0 ≤ rightDeriv f z := hm_deriv.2.trans (monotone_rightDeriv hf hmz.le)
    have hz_mem : z ∈ argminSet f := (mem_argminSet_iff_deriv hf z).mpr ⟨hld_le, hrd_ge⟩
    rw [huniq, mem_singleton_iff] at hz_mem
    linarith
  · refine lt_of_le_of_ne (neg_rightDeriv_sub_nonneg hf hm hx) ?_
    intro hzero
    set z : ℝ := m - x / 2
    have hxz : m - x < z := by dsimp [z]; linarith
    have hzm : z < m := by dsimp [z]; linarith
    have hld_ge : 0 ≤ leftDeriv f z := by
      have h1 : rightDeriv f (m - x) ≤ leftDeriv f z := rightDeriv_le_leftDeriv_of_lt hf hxz
      linarith
    have hrd_le : rightDeriv f z ≤ 0 :=
      (rightDeriv_le_leftDeriv_of_lt hf hzm).trans hm_deriv.1
    have hld_le : leftDeriv f z ≤ 0 := (leftDeriv_le_rightDeriv hf z).trans hrd_le
    have hrd_ge : 0 ≤ rightDeriv f z := hld_ge.trans (leftDeriv_le_rightDeriv hf z)
    have hz_mem : z ∈ argminSet f := (mem_argminSet_iff_deriv hf z).mpr ⟨hld_le, hrd_ge⟩
    rw [huniq, mem_singleton_iff] at hz_mem
    linarith

private lemma hasLaw_comp_of_measurable {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {P : Measure Ω} {Q : Measure S} {Y : Ω → S} (hY : Measurable Y) (hYt : HasLaw Y Q P)
    {g : S → ℝ} (hg : Measurable g) :
    HasLaw (fun ω ↦ g (Y ω)) (Q.map g) P :=
  ⟨(hg.comp hY).aemeasurable, by
    change P.map (g ∘ Y) = Q.map g
    rw [← Measure.map_map hg hY, hYt.map_eq]⟩

private lemma measureReal_mono_ae_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B : Set Ω} (h : A ≤ᵐ[P] B) :
    P.real A ≤ P.real B :=
  ENNReal.toReal_mono (measure_ne_top P B) (measure_mono_ae h)

/-- **Theorem 1, inequality `(7)`** (Ferger `arXiv:2311.17623v1`):
upper-tail exponential bound for `sup_{k ≥ n} (m̂_k - m)`. -/
theorem sup_smallestConvexMEstimator_sub_tail_bound
    {S Ω : Type*} [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
    {Q : Measure S} [IsProbabilityMeasure Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} (hm : m ∈ argminSet (criterionFun Q h t₀))
    {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddBelow (argminSet (empiricalCriterion h t₀ X k ω)))
    {a b : ℝ → ℝ} (hbdd : HasBoundedRightDeriv Q h m a b)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    P.real {ω | ∃ k ≥ n, x < smallestConvexMEstimator h t₀ X k ω - m} ≤
      Real.exp (-2 * (b x - a x) ^ (-2 : ℝ) * (n : ℝ) *
        (rightDeriv (criterionFun Q h t₀) (m + x)) ^ 2) := by
  have hM_cvx := convexOn_criterionFun Q h hmeas hcvx hint t₀
  set η : ℝ := rightDeriv (criterionFun Q h t₀) (m + x)
  have hη_nn : 0 ≤ η := rightDeriv_add_pos_nonneg hM_cvx hm hx
  obtain ⟨hab, hae_Q⟩ := hbdd x hx.ne'
  have hba_pos : 0 < b x - a x := sub_pos.mpr hab
  rcases eq_or_lt_of_le hη_nn with hη0 | hη_pos
  · rw [← hη0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Real.exp_zero]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  · let g : S → ℝ := fun s ↦ -(rightDeriv (h s) (m + x) - η)
    have hg_meas : Measurable g :=
      ((measurable_rightDeriv hmeas hcvx (m + x)).sub measurable_const).neg
    let ξ : ℕ → Ω → ℝ := fun i ω ↦ g (X i ω)
    have hξ_meas : ∀ i, Measurable (ξ i) := fun i ↦ hg_meas.comp (hX i)
    have hξ_indep : iIndepFun ξ P := hindep.comp (fun _ ↦ g) (fun _ ↦ hg_meas)
    have hξ_law : ∀ i, HasLaw (ξ i) (Q.map g) P := fun i ↦
      hasLaw_comp_of_measurable (hX i) (hlaw i) hg_meas
    have hg_bdd_Q : ∀ᵐ s ∂Q, g s ∈ Set.Icc (-(b x) + η) (-(a x) + η) := by
      filter_upwards [hae_Q] with s hs
      rw [mem_Icc] at hs ⊢
      dsimp [g]
      exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hg_bdd_P : ∀ i, ∀ᵐ ω ∂P, ξ i ω ∈ Set.Icc (-(b x) + η) (-(a x) + η) := fun i ↦
      ((hlaw i).ae_iff (hg_meas measurableSet_Icc).mem).mpr hg_bdd_Q
    have hg_int_Q : Integrable id (Q.map g) := by
      have hint_g : Integrable g Q := ((hint (m + x)).1.sub (integrable_const η)).neg
      exact (integrable_map_measure aestronglyMeasurable_id hg_meas.aemeasurable).mpr hint_g
    have hξ_mean : ∀ i, ∫ ω, ξ i ω ∂P = 0 := by
      intro i
      rw [(hξ_law i).integral_eq]
      change ∫ y, id y ∂(Q.map g) = 0
      rw [integral_map hg_meas.aemeasurable measurable_id.aestronglyMeasurable]
      dsimp [id, g, η]
      rw [integral_neg, integral_sub (hint (m + x)).1 (integrable_const _),
        rightDeriv_criterionFun Q h hmeas hcvx hint t₀ (m + x), integral_const,
        probReal_univ, one_smul, sub_self, neg_zero]
    have h_ae_eq : ∀ᵐ ω ∂P,
        (ω ∈ {ω | ∃ k ≥ n, x < smallestConvexMEstimator h t₀ X k ω - m}) ↔
          (ω ∈ {ω | ∃ k ≥ n, η < cesaroAverage ξ (k - 1) ω}) := by
      have hall : ∀ᵐ ω ∂P, ∀ k ≥ n,
          (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
            BddBelow (argminSet (empiricalCriterion h t₀ X k ω)) :=
        ae_all_iff.mpr fun k ↦
          if hk : n ≤ k then (hemp k (hn.trans hk)).mono fun ω hω _ ↦ hω
          else Eventually.of_forall fun _ h ↦ absurd h hk
      filter_upwards [hall] with ω hω
      constructor
      · rintro ⟨k, hk, hlt⟩
        have hk1 : 1 ≤ k := hn.trans hk
        have hlt' : m + x < smallestConvexMEstimator h t₀ X k ω := by linarith
        rw [smallestConvexMEstimator_def,
          lt_smallestArgmin_iff_rightDeriv_neg (convexOn_empiricalCriterion h t₀ X hcvx k ω)
            (hω k hk).1 (hω k hk).2 (m + x),
          rightDeriv_empiricalCriterion h t₀ X hcvx k ω] at hlt'
        refine ⟨k, hk, ?_⟩
        rw [cesaroAverage_def, Nat.sub_add_cancel hk1]
        have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
        have hsum_neg : ∑ i ∈ Finset.range k, rightDeriv (h (X i ω)) (m + x) < 0 := by
          nlinarith [div_pos one_pos hk_pos]
        have hsum_eq : ∑ i ∈ Finset.range k, ξ i ω =
            (k : ℝ) * η - ∑ i ∈ Finset.range k, rightDeriv (h (X i ω)) (m + x) := by
          simp only [ξ, g, neg_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
        rw [hsum_eq, one_div, inv_mul_eq_div, lt_div_iff₀ hk_pos]
        linarith
      · rintro ⟨k, hk, hlt⟩
        have hk1 : 1 ≤ k := hn.trans hk
        have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
        rw [cesaroAverage_def, Nat.sub_add_cancel hk1, one_div, inv_mul_eq_div,
          lt_div_iff₀ hk_pos] at hlt
        have hsum_eq : ∑ i ∈ Finset.range k, ξ i ω =
            (k : ℝ) * η - ∑ i ∈ Finset.range k, rightDeriv (h (X i ω)) (m + x) := by
          simp only [ξ, g, neg_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
        rw [hsum_eq] at hlt
        have hsum_neg : ∑ i ∈ Finset.range k, rightDeriv (h (X i ω)) (m + x) < 0 := by linarith
        have hrd_neg : rightDeriv (empiricalCriterion h t₀ X k ω) (m + x) < 0 := by
          rw [rightDeriv_empiricalCriterion h t₀ X hcvx k ω]
          exact mul_neg_of_pos_of_neg (one_div_pos.mpr hk_pos) hsum_neg
        have hgt : m + x < smallestConvexMEstimator h t₀ X k ω := by
          rw [smallestConvexMEstimator_def,
            lt_smallestArgmin_iff_rightDeriv_neg (convexOn_empiricalCriterion h t₀ X hcvx k ω)
              (hω k hk).1 (hω k hk).2 (m + x)]
          exact hrd_neg
        exact ⟨k, hk, by linarith⟩
    let r : ℝ := 4 * (n : ℝ) * η / (b x - a x) ^ 2
    have hr_pos : 0 < r := by positivity
    have hint_exp : Integrable (fun u ↦ Real.exp (r * u)) (Q.map g) := by
      have hdom : Integrable (fun _ : ℝ ↦ Real.exp (r * (-(a x) + η))) (Q.map g) :=
        integrable_const _
      refine hdom.mono'
        (Real.measurable_exp.comp (measurable_const.mul measurable_id)).aestronglyMeasurable ?_
      filter_upwards [((hξ_law 0).ae_iff measurableSet_Icc.mem).mp (hg_bdd_P 0)] with u hu
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2 hr_pos.le)
    have hmax := measureReal_exists_cesaroAverage_gt_le_mgf hξ_meas hξ_indep hξ_law hg_int_Q
      hn hr_pos hint_exp η
    have hhoeff := mgf_sum_le_hoeffding hξ_indep (fun i ↦ (hξ_meas i).aemeasurable)
      hg_bdd_P hξ_mean (div_pos hr_pos (by positivity : (0 : ℝ) < (n : ℝ))) n
    have hwidth : (-(a x) + η) - (-(b x) + η) = b x - a x := by ring
    rw [hwidth] at hhoeff
    rw [measureReal_congr (Filter.eventuallyEqSet_iff.mpr h_ae_eq)]
    refine hmax.trans ((mul_le_mul_of_nonneg_left hhoeff (Real.exp_pos _).le).trans_eq ?_)
    rw [← Real.exp_add]
    congr 1
    dsimp [r]
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hba_ne : (b x - a x) ≠ 0 := hba_pos.ne'
    rw [Real.rpow_neg hba_pos.le, Real.rpow_two]
    field_simp
    ring

/-- **Theorem 1, inequality `(8)`** (Ferger `arXiv:2311.17623v1`):
lower-tail exponential bound for `inf_{k ≥ n} (m̂_k - m)`. -/
theorem inf_smallestConvexMEstimator_sub_tail_bound
    {S Ω : Type*} [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
    {Q : Measure S} [IsProbabilityMeasure Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} (hm : m ∈ argminSet (criterionFun Q h t₀))
    {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddBelow (argminSet (empiricalCriterion h t₀ X k ω)))
    {a b : ℝ → ℝ} (hbdd : HasBoundedRightDeriv Q h m a b)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    P.real {ω | ∃ k ≥ n, smallestConvexMEstimator h t₀ X k ω - m < -x} ≤
      Real.exp (-2 * (b (-x) - a (-x)) ^ (-2 : ℝ) * (n : ℝ) *
        (rightDeriv (criterionFun Q h t₀) (m - x)) ^ 2) := by
  have hM_cvx := convexOn_criterionFun Q h hmeas hcvx hint t₀
  set η : ℝ := -rightDeriv (criterionFun Q h t₀) (m - x)
  have hη_nn : 0 ≤ η := neg_rightDeriv_sub_nonneg hM_cvx hm hx
  obtain ⟨hab, hae_Q⟩ := hbdd (-x) (neg_ne_zero.mpr hx.ne')
  have hba_pos : 0 < b (-x) - a (-x) := sub_pos.mpr hab
  have hsq : (-rightDeriv (criterionFun Q h t₀) (m - x)) ^ 2 =
      (rightDeriv (criterionFun Q h t₀) (m - x)) ^ 2 := neg_sq _
  rcases eq_or_lt_of_le hη_nn with hη0 | hη_pos
  · have h0 : rightDeriv (criterionFun Q h t₀) (m - x) = 0 := by linarith
    rw [h0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Real.exp_zero]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  · let g : S → ℝ := fun s ↦ rightDeriv (h s) (m - x) - rightDeriv (criterionFun Q h t₀) (m - x)
    have hg_meas : Measurable g :=
      (measurable_rightDeriv hmeas hcvx (m - x)).sub measurable_const
    let ξ : ℕ → Ω → ℝ := fun i ω ↦ g (X i ω)
    have hξ_meas : ∀ i, Measurable (ξ i) := fun i ↦ hg_meas.comp (hX i)
    have hξ_indep : iIndepFun ξ P := hindep.comp (fun _ ↦ g) (fun _ ↦ hg_meas)
    have hξ_law : ∀ i, HasLaw (ξ i) (Q.map g) P := fun i ↦
      hasLaw_comp_of_measurable (hX i) (hlaw i) hg_meas
    have hg_bdd_Q : ∀ᵐ s ∂Q, g s ∈ Set.Icc (a (-x) + η) (b (-x) + η) := by
      filter_upwards [hae_Q] with s hs
      rw [mem_Icc] at hs ⊢
      dsimp [g, η]
      have hsub : m + -x = m - x := by ring
      rw [hsub] at hs
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hg_bdd_P : ∀ i, ∀ᵐ ω ∂P, ξ i ω ∈ Set.Icc (a (-x) + η) (b (-x) + η) := fun i ↦
      ((hlaw i).ae_iff (hg_meas measurableSet_Icc).mem).mpr hg_bdd_Q
    have hg_int_Q : Integrable id (Q.map g) := by
      have hint_g : Integrable g Q := (hint (m - x)).1.sub (integrable_const _)
      exact (integrable_map_measure aestronglyMeasurable_id hg_meas.aemeasurable).mpr hint_g
    have hξ_mean : ∀ i, ∫ ω, ξ i ω ∂P = 0 := by
      intro i
      rw [(hξ_law i).integral_eq]
      change ∫ y, id y ∂(Q.map g) = 0
      rw [integral_map hg_meas.aemeasurable measurable_id.aestronglyMeasurable]
      dsimp [id, g]
      rw [integral_sub (hint (m - x)).1 (integrable_const _),
        rightDeriv_criterionFun Q h hmeas hcvx hint t₀ (m - x), integral_const,
        probReal_univ, one_smul, sub_self]
    have h_ae_sub : {ω | ∃ k ≥ n, smallestConvexMEstimator h t₀ X k ω - m < -x} ≤ᵐ[P]
        {ω | ∃ k ≥ n, η ≤ cesaroAverage ξ (k - 1) ω} := by
      have hall : ∀ᵐ ω ∂P, ∀ k ≥ n,
          (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
            BddBelow (argminSet (empiricalCriterion h t₀ X k ω)) :=
        ae_all_iff.mpr fun k ↦
          if hk : n ≤ k then (hemp k (hn.trans hk)).mono fun ω hω _ ↦ hω
          else Eventually.of_forall fun _ h ↦ absurd h hk
      filter_upwards [hall] with ω hω hlt_ex
      rcases hlt_ex with ⟨k, hk, hlt⟩
      have hk1 : 1 ≤ k := hn.trans hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hle : smallestConvexMEstimator h t₀ X k ω ≤ m - x := by linarith
      rw [smallestConvexMEstimator_def,
        smallestArgmin_le_iff_rightDeriv_nonneg (convexOn_empiricalCriterion h t₀ X hcvx k ω)
          (hω k hk).1 (hω k hk).2 (m - x),
        rightDeriv_empiricalCriterion h t₀ X hcvx k ω] at hle
      refine ⟨k, hk, ?_⟩
      rw [cesaroAverage_def, Nat.sub_add_cancel hk1, one_div, inv_mul_eq_div, le_div_iff₀ hk_pos]
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.range k, rightDeriv (h (X i ω)) (m - x) := by
        nlinarith [div_pos one_pos hk_pos]
      have hsum_eq : ∑ i ∈ Finset.range k, ξ i ω =
          ∑ i ∈ Finset.range k, rightDeriv (h (X i ω)) (m - x) + (k : ℝ) * η := by
        simp only [ξ, g, η, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
      rw [hsum_eq]
      linarith
    let r : ℝ := 4 * (n : ℝ) * η / (b (-x) - a (-x)) ^ 2
    have hr_pos : 0 < r := by positivity
    have hint_exp : Integrable (fun u ↦ Real.exp (r * u)) (Q.map g) := by
      have hdom : Integrable (fun _ : ℝ ↦ Real.exp (r * (b (-x) + η))) (Q.map g) :=
        integrable_const _
      refine hdom.mono'
        (Real.measurable_exp.comp (measurable_const.mul measurable_id)).aestronglyMeasurable ?_
      filter_upwards [((hξ_law 0).ae_iff measurableSet_Icc.mem).mp (hg_bdd_P 0)] with u hu
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2 hr_pos.le)
    have hmax := measureReal_exists_cesaroAverage_ge_le_mgf hξ_meas hξ_indep hξ_law hg_int_Q
      hn hr_pos hint_exp η
    have hhoeff := mgf_sum_le_hoeffding hξ_indep (fun i ↦ (hξ_meas i).aemeasurable)
      hg_bdd_P hξ_mean (div_pos hr_pos (by positivity : (0 : ℝ) < (n : ℝ))) n
    have hwidth : (b (-x) + η) - (a (-x) + η) = b (-x) - a (-x) := by ring
    rw [hwidth] at hhoeff
    refine (measureReal_mono_ae_of_le h_ae_sub).trans
      (hmax.trans ((mul_le_mul_of_nonneg_left hhoeff (Real.exp_pos _).le).trans_eq ?_))
    rw [← Real.exp_add]
    congr 1
    dsimp [r]
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hba_ne : (b (-x) - a (-x)) ≠ 0 := hba_pos.ne'
    rw [Real.rpow_neg hba_pos.le, Real.rpow_two, ← hsq]
    field_simp
    ring

/-- **Theorem 1, inequality `(9)`** (Ferger `arXiv:2311.17623v1`):
two-sided exponential supremal bound for `sup_{k ≥ n} |m̂_k - m|`. -/
theorem sup_abs_smallestConvexMEstimator_sub_tail_bound
    {S Ω : Type*} [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
    {Q : Measure S} [IsProbabilityMeasure Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} (hm : m ∈ argminSet (criterionFun Q h t₀))
    {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddBelow (argminSet (empiricalCriterion h t₀ X k ω)))
    {a b : ℝ → ℝ} (hbdd : HasBoundedRightDeriv Q h m a b)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    P.real {ω | ∃ k ≥ n, x < |smallestConvexMEstimator h t₀ X k ω - m|} ≤
      2 * Real.exp (-2 * (max (b x - a x) (b (-x) - a (-x))) ^ (-2 : ℝ) * (n : ℝ) *
        (min (rightDeriv (criterionFun Q h t₀) (m + x))
          (-rightDeriv (criterionFun Q h t₀) (m - x))) ^ 2) := by
  have hM_cvx := convexOn_criterionFun Q h hmeas hcvx hint t₀
  set A : ℝ := max (b x - a x) (b (-x) - a (-x))
  set d : ℝ := min (rightDeriv (criterionFun Q h t₀) (m + x))
    (-rightDeriv (criterionFun Q h t₀) (m - x))
  have hA1 : 0 < b x - a x := sub_pos.mpr (hbdd x hx.ne').1
  have hA2 : 0 < b (-x) - a (-x) := sub_pos.mpr (hbdd (-x) (neg_ne_zero.mpr hx.ne')).1
  have hA_pos : 0 < A := lt_max_of_lt_left hA1
  have hd_nn : 0 ≤ d := le_min (rightDeriv_add_pos_nonneg hM_cvx hm hx)
    (neg_rightDeriv_sub_nonneg hM_cvx hm hx)
  have hunion : {ω | ∃ k ≥ n, x < |smallestConvexMEstimator h t₀ X k ω - m|} ⊆
      {ω | ∃ k ≥ n, x < smallestConvexMEstimator h t₀ X k ω - m} ∪
        {ω | ∃ k ≥ n, smallestConvexMEstimator h t₀ X k ω - m < -x} := by
    rintro ω ⟨k, hk, hlt⟩
    rw [lt_abs] at hlt
    rcases hlt with h1 | h2
    · exact Or.inl ⟨k, hk, h1⟩
    · exact Or.inr ⟨k, hk, by linarith⟩
  have h1 := sup_smallestConvexMEstimator_sub_tail_bound hmeas hcvx hint hm hX hindep hlaw
    hemp hbdd hn hx
  have h2 := inf_smallestConvexMEstimator_sub_tail_bound hmeas hcvx hint hm hX hindep hlaw
    hemp hbdd hn hx
  have hmon1 : Real.exp (-2 * (b x - a x) ^ (-2 : ℝ) * (n : ℝ) *
      (rightDeriv (criterionFun Q h t₀) (m + x)) ^ 2) ≤
      Real.exp (-2 * A ^ (-2 : ℝ) * (n : ℝ) * d ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    have hinv : A ^ (-2 : ℝ) ≤ (b x - a x) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hA1 (le_max_left _ _) (by norm_num)
    have hsq_le : d ^ 2 ≤ (rightDeriv (criterionFun Q h t₀) (m + x)) ^ 2 :=
      pow_le_pow_left₀ hd_nn (min_le_left _ _) 2
    have hprod := mul_le_mul hinv hsq_le (sq_nonneg _) (Real.rpow_nonneg hA1.le _)
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
    nlinarith
  have hmon2 : Real.exp (-2 * (b (-x) - a (-x)) ^ (-2 : ℝ) * (n : ℝ) *
      (rightDeriv (criterionFun Q h t₀) (m - x)) ^ 2) ≤
      Real.exp (-2 * A ^ (-2 : ℝ) * (n : ℝ) * d ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    have hinv : A ^ (-2 : ℝ) ≤ (b (-x) - a (-x)) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hA2 (le_max_right _ _) (by norm_num)
    have hsq_le : d ^ 2 ≤ (rightDeriv (criterionFun Q h t₀) (m - x)) ^ 2 := by
      rw [← neg_sq (rightDeriv (criterionFun Q h t₀) (m - x))]
      exact pow_le_pow_left₀ hd_nn (min_le_right _ _) 2
    have hprod := mul_le_mul hinv hsq_le (sq_nonneg _) (Real.rpow_nonneg hA2.le _)
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
    nlinarith
  calc P.real {ω | ∃ k ≥ n, x < |smallestConvexMEstimator h t₀ X k ω - m|}
      ≤ P.real ({ω | ∃ k ≥ n, x < smallestConvexMEstimator h t₀ X k ω - m} ∪
          {ω | ∃ k ≥ n, smallestConvexMEstimator h t₀ X k ω - m < -x}) :=
        measureReal_mono hunion
    _ ≤ P.real {ω | ∃ k ≥ n, x < smallestConvexMEstimator h t₀ X k ω - m} +
          P.real {ω | ∃ k ≥ n, smallestConvexMEstimator h t₀ X k ω - m < -x} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-2 * A ^ (-2 : ℝ) * (n : ℝ) * d ^ 2) +
          Real.exp (-2 * A ^ (-2 : ℝ) * (n : ℝ) * d ^ 2) :=
        add_le_add (h1.trans hmon1) (h2.trans hmon2)
    _ = 2 * Real.exp (-2 * A ^ (-2 : ℝ) * (n : ℝ) * d ^ 2) := by ring

private lemma exists_pos_rate_of_centered_mgf_nhds {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hmean : ∫ ω, Y ω ∂P = 0) {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    (hint : ∀ θ ∈ Set.Ioo (-θ₀) θ₀, Integrable (fun ω ↦ Real.exp (θ * Y ω)) P)
    {η : ℝ} (hη : 0 < η) :
    ∃ θ ∈ Set.Ioo 0 θ₀, 0 < η * θ - cgf Y P θ := by
  have hsub_int : Set.Ioo (-θ₀) θ₀ ⊆ integrableExpSet Y P := fun θ hθ ↦ hint θ hθ
  have h0_int : (0 : ℝ) ∈ interior (integrableExpSet Y P) :=
    mem_interior.mpr ⟨Set.Ioo (-θ₀) θ₀, hsub_int, isOpen_Ioo, ⟨by linarith, hθ₀⟩⟩
  have hderiv_cgf : HasDerivAt (cgf Y P) 0 0 := by
    have hd := (analyticAt_cgf h0_int).differentiableAt.hasDerivAt
    rwa [deriv_cgf_zero h0_int, hmean, zero_div] at hd
  have hcgf0 : cgf Y P 0 = 0 := by simp [cgf]
  have hd : HasDerivAt (fun θ ↦ η * θ - cgf Y P θ) η 0 := by
    have h1 : HasDerivAt (fun θ : ℝ ↦ η * θ) η 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul η
    convert h1.sub hderiv_cgf using 1
    ring
  have hlim : Tendsto (fun θ ↦ (η * θ - cgf Y P θ) / θ) (𝓝[>] 0) (𝓝 η) := by
    have hs := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hd.hasDerivWithinAt
    refine hs.congr fun θ ↦ ?_
    simp [slope_def_field, hcgf0]
  have hev : ∀ᶠ θ in 𝓝[>] 0, η / 2 < (η * θ - cgf Y P θ) / θ ∧ θ < θ₀ :=
    (hlim.eventually (eventually_gt_nhds (half_lt_self hη))).and
      ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually (eventually_lt_nhds hθ₀))
  obtain ⟨θ, ⟨hθ_gt, hθ_lt⟩, hθ_pos⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨θ, ⟨hθ_pos, hθ_lt⟩, ?_⟩
  have hmul : (η / 2) * θ < η * θ - cgf Y P θ := (lt_div_iff₀ hθ_pos).mp hθ_gt
  have hhalf : 0 < (η / 2) * θ := mul_pos (half_pos hη) hθ_pos
  linarith

private lemma integrable_exp_scaled_cesaroAverage {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} (hξ : ∀ i, Measurable (ξ i))
    (hindep : iIndepFun ξ P) {ν : Measure ℝ} (hlaw : ∀ i, HasLaw (ξ i) ν P)
    {θ : ℝ} (hint_exp : Integrable (fun x ↦ Real.exp (θ * x)) ν)
    {n k : ℕ} (hn : 1 ≤ n) (hnk : n ≤ k + 1) :
    Integrable (fun ω ↦ Real.exp (((n : ℝ) * θ) * cesaroAverage ξ k ω)) P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ Real.exp (((n : ℝ) * θ) * cesaroAverage ξ k ω)) P :=
    (Real.measurable_exp.comp
      (measurable_const.mul (measurable_cesaroAverage hξ k))).aestronglyMeasurable
  have hsum_int : Integrable (fun ω ↦ Real.exp (θ * ∑ i ∈ Finset.range (k + 1), ξ i ω)) P := by
    have h1 := hindep.integrable_exp_mul_sum hξ (s := Finset.range (k + 1)) (t := θ) fun i _ ↦ by
      simpa [Function.comp_def] using (hlaw i).integrable_comp hint_exp
    simpa [Finset.sum_apply] using h1
  refine ((integrable_const (1 : ℝ)).add hsum_int).mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
  simp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set α : ℝ := (n : ℝ) / ((k + 1 : ℕ) : ℝ)
  have hα0 : 0 ≤ α := div_nonneg hn_pos.le hk_pos.le
  have hα1 : α ≤ 1 := (div_le_one hk_pos).mpr (Nat.cast_le.mpr hnk)
  have harg : ((n : ℝ) * θ) * cesaroAverage ξ k ω =
      α * (θ * ∑ i ∈ Finset.range (k + 1), ξ i ω) := by
    rw [cesaroAverage_def]
    dsimp [α]
    field_simp [hk_pos.ne']
  rw [harg]
  by_cases hy : θ * ∑ i ∈ Finset.range (k + 1), ξ i ω ≤ 0
  · have h1 : Real.exp (α * (θ * ∑ i ∈ Finset.range (k + 1), ξ i ω)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hα0 hy)
    linarith [Real.exp_pos (θ * ∑ i ∈ Finset.range (k + 1), ξ i ω)]
  · push Not at hy
    have h1 : Real.exp (α * (θ * ∑ i ∈ Finset.range (k + 1), ξ i ω)) ≤
        Real.exp (θ * ∑ i ∈ Finset.range (k + 1), ξ i ω) :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_left hy.le hα1)
    linarith

private lemma measureReal_exists_cesaroAverage_ge_le_mgf_scaled
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → ℝ} (hξ : ∀ i, Measurable (ξ i))
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hindep : iIndepFun ξ P) (hlaw : ∀ i, HasLaw (ξ i) ν P) (hint : Integrable id ν)
    {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ : 0 < θ)
    (hint_exp : Integrable (fun x ↦ Real.exp (θ * x)) ν) (η : ℝ) :
    P.real {ω | ∃ k ≥ n, η ≤ cesaroAverage ξ (k - 1) ω} ≤
      Real.exp (-((n : ℝ) * θ) * η) * mgf (fun ω ↦ ∑ i ∈ Finset.range n, ξ i ω) P θ := by
  set h : ℝ := (n : ℝ) * θ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hh : 0 < h := mul_pos hn_pos hθ
  let E : ℕ → Set Ω := fun m ↦
    {ω | ∃ k ∈ Finset.Icc n (n + m), η ≤ cesaroAverage ξ (k - 1) ω}
  have hE_mono : Monotone E := by
    intro a b hab ω ⟨k, hk, hle⟩
    rw [Finset.mem_Icc] at hk
    exact ⟨k, Finset.mem_Icc.mpr ⟨hk.1, hk.2.trans (Nat.add_le_add_left hab n)⟩, hle⟩
  have hE_union : (⋃ m : ℕ, E m) = {ω | ∃ k ≥ n, η ≤ cesaroAverage ξ (k - 1) ω} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_Icc, E]
    constructor
    · rintro ⟨m, k, ⟨hkn, _⟩, hle⟩; exact ⟨k, hkn, hle⟩
    · rintro ⟨k, hkn, hle⟩; exact ⟨k - n, k, ⟨hkn, by omega⟩, hle⟩
  have hfin_bound : ∀ m : ℕ,
      P.real (E m) ≤ Real.exp (-h * η) *
        mgf (fun ω ↦ ∑ i ∈ Finset.range n, ξ i ω) P θ := by
    intro m
    set l : ℕ := n + m
    have hnl : n ≤ l := Nat.le_add_right n m
    have hmart := martingale_reversedCesaro hξ hindep hlaw hint hn hnl
    have hsub : Submartingale
        (fun j ω ↦ Real.exp (h * reversedCesaro ξ l (min j (l - n)) ω))
        (reversedCesaroFiltration ξ hξ l n) P :=
      martingale_submartingale_convex_comp (φ := fun u : ℝ ↦ Real.exp (h * u)) hmart
        (convexOn_exp.comp_linearMap (h • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)))
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))
        (fun j ↦ by
          refine integrable_exp_scaled_cesaroAverage hξ hindep hlaw hint_exp hn ?_
          have hmin_le : min j (l - n) ≤ l - n := min_le_right _ _
          omega)
    let ε : ℝ≥0 := ⟨Real.exp (h * η), (Real.exp_pos _).le⟩
    have hmax := maximal_ineq hsub (fun _ _ ↦ (Real.exp_pos _).le) (ε := ε) (l - n)
    set M : Set Ω := {ω | (ε : ℝ) ≤ (Finset.range (l - n + 1)).sup'
      Finset.nonempty_range_add_one fun j ↦
        Real.exp (h * reversedCesaro ξ l (min j (l - n)) ω)}
    have hEM : E m ⊆ M := by
      intro ω ⟨k, hk, hle⟩
      rw [Finset.mem_Icc] at hk
      rw [Set.mem_ofPred_eq]
      let j : ℕ := l - k
      have hj_mem : j ∈ Finset.range (l - n + 1) := Finset.mem_range.mpr (by omega)
      have hj_le : j ≤ l - n := by omega
      have hidx : l - 1 - min j (l - n) = k - 1 := by
        rw [Nat.min_eq_left hj_le]; omega
      have hexp_le : (ε : ℝ) ≤ Real.exp (h * reversedCesaro ξ l (min j (l - n)) ω) := by
        dsimp only [ε]
        rw [reversedCesaro_def, hidx]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hh.le)
      exact hexp_le.trans (Finset.le_sup' (fun j' ↦
        Real.exp (h * reversedCesaro ξ l (min j' (l - n)) ω)) hj_mem)
    have hterm_eq : (fun ω ↦ Real.exp (h * reversedCesaro ξ l (min (l - n) (l - n)) ω)) =
        fun ω ↦ Real.exp (θ * ∑ i ∈ Finset.range n, ξ i ω) := by
      ext ω
      rw [Nat.min_self, reversedCesaro_l_sub ξ hn hnl, cesaroAverage_def,
        Nat.sub_add_cancel hn]
      dsimp [h]
      have : (n : ℝ) * θ * (1 / (n : ℝ) * ∑ i ∈ Finset.range n, ξ i ω) =
          θ * ∑ i ∈ Finset.range n, ξ i ω := by
        rw [one_div, ← mul_assoc, mul_comm ((n : ℝ) * θ) (n : ℝ)⁻¹, ← mul_assoc,
          inv_mul_cancel₀ hn_pos.ne', one_mul]
      rw [this]
    have hmax_real : Real.exp (h * η) * P.real M ≤
        mgf (fun ω ↦ ∑ i ∈ Finset.range n, ξ i ω) P θ := by
      have hint_term : Integrable
          (fun ω ↦ Real.exp (h * reversedCesaro ξ l (min (l - n) (l - n)) ω)) P := by
        simp_rw [reversedCesaro_def]
        refine integrable_exp_scaled_cesaroAverage hξ hindep hlaw hint_exp hn ?_
        have hmin_le : min (l - n) (l - n) ≤ l - n := min_le_right _ _
        omega
      have hint_nn : 0 ≤ ∫ ω in M,
          Real.exp (h * reversedCesaro ξ l (min (l - n) (l - n)) ω) ∂P :=
        setIntegral_nonneg_of_ae (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      have h1 := (ENNReal.toReal_le_toReal
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top P M))
        ENNReal.ofReal_ne_top).mpr hmax
      rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal hint_nn] at h1
      dsimp only [ε] at h1
      refine h1.trans ?_
      refine (setIntegral_le_integral hint_term
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)).trans_eq ?_
      rw [hterm_eq]; rfl
    calc P.real (E m) ≤ P.real M := measureReal_mono hEM
      _ = Real.exp (-h * η) * (Real.exp (h * η) * P.real M) := by
          rw [← mul_assoc, ← Real.exp_add, show -h * η + h * η = 0 by ring,
            Real.exp_zero, one_mul]
      _ ≤ Real.exp (-h * η) * mgf (fun ω ↦ ∑ i ∈ Finset.range n, ξ i ω) P θ :=
          mul_le_mul_of_nonneg_left hmax_real (Real.exp_pos _).le
  have htend : Tendsto (fun m ↦ P.real (E m)) atTop
      (𝓝 (P.real (⋃ m : ℕ, E m))) :=
    (ENNReal.continuousAt_toReal (measure_ne_top P (⋃ m : ℕ, E m))).tendsto.comp
      (tendsto_measure_iUnion_atTop (μ := P) hE_mono)
  rw [← hE_union]
  exact le_of_tendsto' htend hfin_bound

private lemma measureReal_exists_cesaroAverage_gt_le_mgf_scaled
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → ℝ} (hξ : ∀ i, Measurable (ξ i))
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hindep : iIndepFun ξ P) (hlaw : ∀ i, HasLaw (ξ i) ν P) (hint : Integrable id ν)
    {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ : 0 < θ)
    (hint_exp : Integrable (fun x ↦ Real.exp (θ * x)) ν) (η : ℝ) :
    P.real {ω | ∃ k ≥ n, η < cesaroAverage ξ (k - 1) ω} ≤
      Real.exp (-((n : ℝ) * θ) * η) * mgf (fun ω ↦ ∑ i ∈ Finset.range n, ξ i ω) P θ :=
  (measureReal_mono (by rintro ω ⟨k, hk, hlt⟩; exact ⟨k, hk, hlt.le⟩)).trans
    (measureReal_exists_cesaroAverage_ge_le_mgf_scaled hξ hindep hlaw hint hn hθ hint_exp η)

/-- **Cramér–Chernoff one-sided and two-sided exponential supremal bounds under local MGF
finiteness** (Ferger `arXiv:2311.17623v1`, `(22)`, `(24)`–`(26)`, `\label{e1}`–`\label{e3}`): when
`m` is the unique minimizer of `M` and `D^+ h(X_1, m + x)` has a finite moment generating function
in a neighborhood of `0` for all `x ∈ [-x₀, x₀]`, there exist positive rate functions
`β₁, β₂ : ℝ → ℝ` on `(0, ∞)` yielding exponential bounds for `sup_{k ≥ n} (m̂_k - m)`,
`inf_{k ≥ n} (m̂_k - m)`, and `sup_{k ≥ n} |m̂_k - m|`. -/
theorem sup_and_inf_tail_bound_of_mgf
    {S Ω : Type*} [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
    {Q : Measure S} [IsProbabilityMeasure Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} (huniq : argminSet (criterionFun Q h t₀) = {m})
    {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddBelow (argminSet (empiricalCriterion h t₀ X k ω)))
    {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hmgf : ∀ x ∈ Set.Icc (-x₀) x₀, ∃ θ₀ > 0, ∀ θ ∈ Set.Ioo (-θ₀) θ₀,
      Integrable (fun s ↦ Real.exp (θ * rightDeriv (h s) (m + x))) Q) :
    ∃ β₁ β₂ : ℝ → ℝ, (∀ x > 0, 0 < β₁ x) ∧ (∀ x > 0, 0 < β₂ x) ∧
      (∀ x > 0, ∀ n ≥ 1,
        P.real {ω | ∃ k ≥ n, x < smallestConvexMEstimator h t₀ X k ω - m} ≤
          Real.exp (-β₁ x * (n : ℝ))) ∧
      (∀ x > 0, ∀ n ≥ 1,
        P.real {ω | ∃ k ≥ n, smallestConvexMEstimator h t₀ X k ω - m < -x} ≤
          Real.exp (-β₂ x * (n : ℝ))) ∧
      (∀ x > 0, ∀ n ≥ 1,
        P.real {ω | ∃ k ≥ n, x < |smallestConvexMEstimator h t₀ X k ω - m|} ≤
          2 * Real.exp (-min (β₁ x) (β₂ x) * (n : ℝ))) := by
  have hM_cvx := convexOn_criterionFun Q h hmeas hcvx hint t₀
  have hpoint : ∀ x ∈ Set.Ioo 0 x₀, ∃ b₁ > 0, ∃ b₂ > 0,
      (∀ n ≥ 1, P.real {ω | ∃ k ≥ n, x < smallestConvexMEstimator h t₀ X k ω - m} ≤
        Real.exp (-b₁ * (n : ℝ))) ∧
      (∀ n ≥ 1, P.real {ω | ∃ k ≥ n, smallestConvexMEstimator h t₀ X k ω - m < -x} ≤
        Real.exp (-b₂ * (n : ℝ))) := by
    rintro x ⟨hx_pos, hx_lt⟩
    have hd_pos := min_rightDeriv_pos_of_unique_argmin hM_cvx huniq hx_pos
    set η₁ : ℝ := rightDeriv (criterionFun Q h t₀) (m + x)
    set η₂ : ℝ := -rightDeriv (criterionFun Q h t₀) (m - x)
    have hη₁ : 0 < η₁ := lt_of_lt_of_le hd_pos (min_le_left _ _)
    have hη₂ : 0 < η₂ := lt_of_lt_of_le hd_pos (min_le_right _ _)
    obtain ⟨θ₁₀, hθ₁₀_pos, hmgf₁⟩ := hmgf x ⟨by linarith, hx_lt.le⟩
    obtain ⟨θ₂₀, hθ₂₀_pos, hmgf₂⟩ := hmgf (-x) ⟨by linarith, by linarith⟩
    let g₁ : S → ℝ := fun s ↦ -(rightDeriv (h s) (m + x) - η₁)
    have hg₁_meas : Measurable g₁ :=
      ((measurable_rightDeriv hmeas hcvx (m + x)).sub measurable_const).neg
    let ξ₁ : ℕ → Ω → ℝ := fun i ω ↦ g₁ (X i ω)
    have hξ₁_meas : ∀ i, Measurable (ξ₁ i) := fun i ↦ hg₁_meas.comp (hX i)
    have hξ₁_indep : iIndepFun ξ₁ P := hindep.comp (fun _ ↦ g₁) (fun _ ↦ hg₁_meas)
    have hξ₁_law : ∀ i, HasLaw (ξ₁ i) (Q.map g₁) P := fun i ↦
      hasLaw_comp_of_measurable (hX i) (hlaw i) hg₁_meas
    have hg₁_int : Integrable id (Q.map g₁) :=
      (integrable_map_measure aestronglyMeasurable_id hg₁_meas.aemeasurable).mpr
        ((hint (m + x)).1.sub (integrable_const _)).neg
    have hξ₁_mean : ∀ i, ∫ ω, ξ₁ i ω ∂P = 0 := by
      intro i
      rw [(hξ₁_law i).integral_eq]
      change ∫ y, id y ∂(Q.map g₁) = 0
      rw [integral_map hg₁_meas.aemeasurable measurable_id.aestronglyMeasurable]
      dsimp [g₁, η₁]
      rw [integral_neg, integral_sub (hint (m + x)).1 (integrable_const _),
        rightDeriv_criterionFun Q h hmeas hcvx hint t₀ (m + x), integral_const,
        probReal_univ, one_smul, sub_self, neg_zero]
    have hint_ξ₁ : ∀ θ ∈ Set.Ioo (-θ₁₀) θ₁₀, Integrable (fun ω ↦ Real.exp (θ * ξ₁ 0 ω)) P := by
      intro θ hθ
      have hneg_θ : -θ ∈ Set.Ioo (-θ₁₀) θ₁₀ := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
      have hQ := (hmgf₁ (-θ) hneg_θ).mul_const (Real.exp (θ * η₁))
      have hP : Integrable (fun ω ↦ Real.exp (-θ * rightDeriv (h (X 0 ω)) (m + x)) *
          Real.exp (θ * η₁)) P := by
        simpa [Function.comp_def] using (hlaw 0).integrable_comp hQ
      refine hP.congr (Eventually.of_forall fun ω ↦ ?_)
      dsimp [ξ₁, g₁]
      rw [← Real.exp_add]
      congr 1; ring
    obtain ⟨θ₁, hθ₁_mem, hb₁_pos⟩ :=
      exists_pos_rate_of_centered_mgf_nhds (hξ₁_mean 0) hθ₁₀_pos hint_ξ₁ hη₁
    let g₂ : S → ℝ := fun s ↦ rightDeriv (h s) (m - x) - rightDeriv (criterionFun Q h t₀) (m - x)
    have hg₂_meas : Measurable g₂ :=
      (measurable_rightDeriv hmeas hcvx (m - x)).sub measurable_const
    let ξ₂ : ℕ → Ω → ℝ := fun i ω ↦ g₂ (X i ω)
    have hξ₂_meas : ∀ i, Measurable (ξ₂ i) := fun i ↦ hg₂_meas.comp (hX i)
    have hξ₂_indep : iIndepFun ξ₂ P := hindep.comp (fun _ ↦ g₂) (fun _ ↦ hg₂_meas)
    have hξ₂_law : ∀ i, HasLaw (ξ₂ i) (Q.map g₂) P := fun i ↦
      hasLaw_comp_of_measurable (hX i) (hlaw i) hg₂_meas
    have hg₂_int : Integrable id (Q.map g₂) :=
      (integrable_map_measure aestronglyMeasurable_id hg₂_meas.aemeasurable).mpr
        ((hint (m - x)).1.sub (integrable_const _))
    have hξ₂_mean : ∀ i, ∫ ω, ξ₂ i ω ∂P = 0 := by
      intro i
      rw [(hξ₂_law i).integral_eq]
      change ∫ y, id y ∂(Q.map g₂) = 0
      rw [integral_map hg₂_meas.aemeasurable measurable_id.aestronglyMeasurable]
      dsimp [g₂]
      rw [integral_sub (hint (m - x)).1 (integrable_const _),
        rightDeriv_criterionFun Q h hmeas hcvx hint t₀ (m - x), integral_const,
        probReal_univ, one_smul, sub_self]
    have hint_ξ₂ : ∀ θ ∈ Set.Ioo (-θ₂₀) θ₂₀, Integrable (fun ω ↦ Real.exp (θ * ξ₂ 0 ω)) P := by
      intro θ hθ
      have hQ := (hmgf₂ θ hθ).mul_const (Real.exp (θ * η₂))
      have hP : Integrable (fun ω ↦ Real.exp (θ * rightDeriv (h (X 0 ω)) (m + -x)) *
          Real.exp (θ * η₂)) P := by
        simpa [Function.comp_def] using (hlaw 0).integrable_comp hQ
      refine hP.congr (Eventually.of_forall fun ω ↦ ?_)
      dsimp [ξ₂, g₂, η₂]
      rw [← Real.exp_add]
      congr 1
      have hsub : m + -x = m - x := by ring
      rw [hsub]; ring
    obtain ⟨θ₂, hθ₂_mem, hb₂_pos⟩ :=
      exists_pos_rate_of_centered_mgf_nhds (hξ₂_mean 0) hθ₂₀_pos hint_ξ₂ hη₂
    set b₁ : ℝ := η₁ * θ₁ - cgf (ξ₁ 0) P θ₁
    set b₂ : ℝ := η₂ * θ₂ - cgf (ξ₂ 0) P θ₂
    refine ⟨b₁, hb₁_pos, b₂, hb₂_pos, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hall_emp : ∀ᵐ ω ∂P, ∀ k ≥ n,
          (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
            BddBelow (argminSet (empiricalCriterion h t₀ X k ω)) := by
        refine ae_all_iff.mpr fun k ↦ ?_
        rcases Nat.lt_or_ge k n with hlt | hge
        · exact Eventually.of_forall fun _ hk ↦ absurd hk (not_le.mpr hlt)
        · exact (hemp k (hn.trans hge)).mono fun ω hω _ ↦ hω
      have h_ae_eq₁ : ∀ᵐ ω ∂P,
          (ω ∈ {ω | ∃ k ≥ n, x < smallestConvexMEstimator h t₀ X k ω - m}) ↔
            (ω ∈ {ω | ∃ k ≥ n, η₁ < cesaroAverage ξ₁ (k - 1) ω}) := by
        filter_upwards [hall_emp] with ω hω
        constructor
        · rintro ⟨k, hk, hlt⟩
          have hk1 : 1 ≤ k := hn.trans hk
          have hlt' : m + x < smallestConvexMEstimator h t₀ X k ω := by linarith
          rw [smallestConvexMEstimator_def,
            lt_smallestArgmin_iff_rightDeriv_neg (convexOn_empiricalCriterion h t₀ X hcvx k ω)
              (hω k hk).1 (hω k hk).2 (m + x),
            rightDeriv_empiricalCriterion h t₀ X hcvx k ω] at hlt'
          refine ⟨k, hk, ?_⟩
          rw [cesaroAverage_def, Nat.sub_add_cancel hk1]
          have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
          have hsum_neg : ∑ i ∈ Finset.range k, rightDeriv (h (X i ω)) (m + x) < 0 := by
            nlinarith [div_pos one_pos hk_pos]
          have hsum_eq : ∑ i ∈ Finset.range k, ξ₁ i ω =
              (k : ℝ) * η₁ - ∑ i ∈ Finset.range k, rightDeriv (h (X i ω)) (m + x) := by
            dsimp [ξ₁, g₁]
            simp only [neg_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
              nsmul_eq_mul]
          rw [hsum_eq, one_div, inv_mul_eq_div, lt_div_iff₀ hk_pos]
          linarith
        · rintro ⟨k, hk, hlt⟩
          have hk1 : 1 ≤ k := hn.trans hk
          have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
          rw [cesaroAverage_def, Nat.sub_add_cancel hk1, one_div, inv_mul_eq_div,
            lt_div_iff₀ hk_pos] at hlt
          have hsum_eq : ∑ i ∈ Finset.range k, ξ₁ i ω =
              (k : ℝ) * η₁ - ∑ i ∈ Finset.range k, rightDeriv (h (X i ω)) (m + x) := by
            dsimp [ξ₁, g₁]
            simp only [neg_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
              nsmul_eq_mul]
          rw [hsum_eq] at hlt
          have hrd_neg : rightDeriv (empiricalCriterion h t₀ X k ω) (m + x) < 0 := by
            rw [rightDeriv_empiricalCriterion h t₀ X hcvx k ω]
            exact mul_neg_of_pos_of_neg (one_div_pos.mpr hk_pos) (by linarith)
          have hgt : m + x < smallestConvexMEstimator h t₀ X k ω := by
            rw [smallestConvexMEstimator_def,
              lt_smallestArgmin_iff_rightDeriv_neg (convexOn_empiricalCriterion h t₀ X hcvx k ω)
                (hω k hk).1 (hω k hk).2 (m + x)]
            exact hrd_neg
          exact ⟨k, hk, by linarith⟩
      have hint_exp₁_Q : Integrable (fun u ↦ Real.exp (θ₁ * u)) (Q.map g₁) := by
        have hneg_θ₁ : -θ₁ ∈ Set.Ioo (-θ₁₀) θ₁₀ :=
          ⟨by linarith [hθ₁_mem.2], by linarith [hθ₁_mem.1]⟩
        have hQ := (hmgf₁ (-θ₁) hneg_θ₁).mul_const (Real.exp (θ₁ * η₁))
        refine (integrable_map_measure
          (Real.measurable_exp.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
          hg₁_meas.aemeasurable).mpr (hQ.congr (Eventually.of_forall fun s ↦ ?_))
        dsimp [Function.comp_def, g₁]
        rw [← Real.exp_add]
        congr 1; ring
      have hmax₁ :=
        measureReal_exists_cesaroAverage_gt_le_mgf_scaled hξ₁_meas hξ₁_indep hξ₁_law hg₁_int
          hn hθ₁_mem.1 hint_exp₁_Q η₁
      have hmgf_sum₁ : mgf (fun ω ↦ ∑ i ∈ Finset.range n, ξ₁ i ω) P θ₁ =
          Real.exp (cgf (ξ₁ 0) P θ₁ * (n : ℝ)) := by
        have hint_0 : Integrable (fun ω ↦ Real.exp (θ₁ * ξ₁ 0 ω)) P :=
          hint_ξ₁ θ₁ ⟨by linarith [hθ₁_mem.1, hθ₁₀_pos], hθ₁_mem.2⟩
        have hsum_fn : (fun ω ↦ ∑ i ∈ Finset.range n, ξ₁ i ω) = ∑ i ∈ Finset.range n, ξ₁ i := by
          funext ω; exact (Finset.sum_apply ω (Finset.range n) ξ₁).symm
        have h1 := ProbabilityTheory.mgf_sum_of_identDistrib hξ₁_meas hξ₁_indep
          (fun i _ j _ ↦ (hξ₁_law i).identDistrib (hξ₁_law j))
          (Finset.mem_range.mpr (by omega : 0 < n)) θ₁
        rw [hsum_fn, h1, Finset.card_range, cgf, Real.exp_mul,
          Real.exp_log (mgf_pos hint_0), ← Real.rpow_natCast]
      rw [hmgf_sum₁, ← Real.exp_add] at hmax₁
      have hb₁_eq : -((n : ℝ) * θ₁) * η₁ + cgf (ξ₁ 0) P θ₁ * (n : ℝ) = -b₁ * (n : ℝ) := by
        dsimp [b₁]; ring
      rw [hb₁_eq] at hmax₁
      rw [measureReal_congr (Filter.eventuallyEqSet_iff.mpr h_ae_eq₁)]
      exact hmax₁
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hall_emp : ∀ᵐ ω ∂P, ∀ k ≥ n,
          (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
            BddBelow (argminSet (empiricalCriterion h t₀ X k ω)) := by
        refine ae_all_iff.mpr fun k ↦ ?_
        rcases Nat.lt_or_ge k n with hlt | hge
        · exact Eventually.of_forall fun _ hk ↦ absurd hk (not_le.mpr hlt)
        · exact (hemp k (hn.trans hge)).mono fun ω hω _ ↦ hω
      have h_ae_sub₂ : {ω | ∃ k ≥ n, smallestConvexMEstimator h t₀ X k ω - m < -x} ≤ᵐ[P]
          {ω | ∃ k ≥ n, η₂ ≤ cesaroAverage ξ₂ (k - 1) ω} := by
        filter_upwards [hall_emp] with ω hω hlt_ex
        rcases hlt_ex with ⟨k, hk, hlt⟩
        have hk1 : 1 ≤ k := hn.trans hk
        have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
        have hle : smallestConvexMEstimator h t₀ X k ω ≤ m - x := by linarith
        rw [smallestConvexMEstimator_def,
          smallestArgmin_le_iff_rightDeriv_nonneg (convexOn_empiricalCriterion h t₀ X hcvx k ω)
            (hω k hk).1 (hω k hk).2 (m - x),
          rightDeriv_empiricalCriterion h t₀ X hcvx k ω] at hle
        refine ⟨k, hk, ?_⟩
        rw [cesaroAverage_def, Nat.sub_add_cancel hk1, one_div, inv_mul_eq_div, le_div_iff₀ hk_pos]
        have hsum_nn : 0 ≤ ∑ i ∈ Finset.range k, rightDeriv (h (X i ω)) (m - x) := by
          nlinarith [div_pos one_pos hk_pos]
        have hsum_eq : ∑ i ∈ Finset.range k, ξ₂ i ω =
            ∑ i ∈ Finset.range k, rightDeriv (h (X i ω)) (m - x) + (k : ℝ) * η₂ := by
          dsimp [ξ₂, g₂, η₂]
          simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul]
        rw [hsum_eq]; linarith
      have hint_exp₂_Q : Integrable (fun u ↦ Real.exp (θ₂ * u)) (Q.map g₂) := by
        have hθ₂_in : θ₂ ∈ Set.Ioo (-θ₂₀) θ₂₀ := ⟨by linarith [hθ₂_mem.1, hθ₂₀_pos], hθ₂_mem.2⟩
        have hQ := (hmgf₂ θ₂ hθ₂_in).mul_const (Real.exp (θ₂ * η₂))
        refine (integrable_map_measure
          (Real.measurable_exp.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
          hg₂_meas.aemeasurable).mpr (hQ.congr (Eventually.of_forall fun s ↦ ?_))
        dsimp [Function.comp_def, g₂, η₂]
        rw [← Real.exp_add]
        congr 1
        have hsub : m + -x = m - x := by ring
        rw [hsub]; ring
      have hmax₂ :=
        measureReal_exists_cesaroAverage_ge_le_mgf_scaled hξ₂_meas hξ₂_indep hξ₂_law hg₂_int
          hn hθ₂_mem.1 hint_exp₂_Q η₂
      have hmgf_sum₂ : mgf (fun ω ↦ ∑ i ∈ Finset.range n, ξ₂ i ω) P θ₂ =
          Real.exp (cgf (ξ₂ 0) P θ₂ * (n : ℝ)) := by
        have hint_0 : Integrable (fun ω ↦ Real.exp (θ₂ * ξ₂ 0 ω)) P :=
          hint_ξ₂ θ₂ ⟨by linarith [hθ₂_mem.1, hθ₂₀_pos], hθ₂_mem.2⟩
        have hsum_fn : (fun ω ↦ ∑ i ∈ Finset.range n, ξ₂ i ω) = ∑ i ∈ Finset.range n, ξ₂ i := by
          funext ω; exact (Finset.sum_apply ω (Finset.range n) ξ₂).symm
        have h1 := ProbabilityTheory.mgf_sum_of_identDistrib hξ₂_meas hξ₂_indep
          (fun i _ j _ ↦ (hξ₂_law i).identDistrib (hξ₂_law j))
          (Finset.mem_range.mpr (by omega : 0 < n)) θ₂
        rw [hsum_fn, h1, Finset.card_range, cgf, Real.exp_mul,
          Real.exp_log (mgf_pos hint_0), ← Real.rpow_natCast]
      rw [hmgf_sum₂, ← Real.exp_add] at hmax₂
      have hb₂_eq : -((n : ℝ) * θ₂) * η₂ + cgf (ξ₂ 0) P θ₂ * (n : ℝ) = -b₂ * (n : ℝ) := by
        dsimp [b₂]; ring
      rw [hb₂_eq] at hmax₂
      exact (measureReal_mono_ae_of_le h_ae_sub₂).trans hmax₂
  choose b₁ hb₁_pos b₂ hb₂_pos hb₁_bound hb₂_bound using
    fun (p : {x : ℝ // x ∈ Set.Ioo 0 x₀}) ↦ hpoint p.1 p.2
  let β₁ : ℝ → ℝ := fun x ↦ if hx : 0 < x then
    b₁ ⟨min x (x₀ / 2), ⟨lt_min hx (half_pos hx₀), (min_le_right _ _).trans_lt (half_lt_self hx₀)⟩⟩
    else 1
  let β₂ : ℝ → ℝ := fun x ↦ if hx : 0 < x then
    b₂ ⟨min x (x₀ / 2), ⟨lt_min hx (half_pos hx₀), (min_le_right _ _).trans_lt (half_lt_self hx₀)⟩⟩
    else 1
  have hβ₁_pos : ∀ x > 0, 0 < β₁ x := fun x hx ↦ by
    simp only [β₁, hx, ↓reduceDIte]
    exact hb₁_pos _
  have hβ₂_pos : ∀ x > 0, 0 < β₂ x := fun x hx ↦ by
    simp only [β₂, hx, ↓reduceDIte]
    exact hb₂_pos _
  have hsup_bound : ∀ x > 0, ∀ n ≥ 1,
      P.real {ω | ∃ k ≥ n, x < smallestConvexMEstimator h t₀ X k ω - m} ≤
        Real.exp (-β₁ x * (n : ℝ)) := by
    intro x hx n hn
    simp only [β₁, hx, ↓reduceDIte]
    set y : ℝ := min x (x₀ / 2)
    have hy_mem : y ∈ Set.Ioo 0 x₀ :=
      ⟨lt_min hx (half_pos hx₀), (min_le_right _ _).trans_lt (half_lt_self hx₀)⟩
    have hy_le : y ≤ x := min_le_left _ _
    have hsub_ev : {ω | ∃ k ≥ n, x < smallestConvexMEstimator h t₀ X k ω - m} ⊆
        {ω | ∃ k ≥ n, y < smallestConvexMEstimator h t₀ X k ω - m} := by
      rintro ω ⟨k, hk, hlt⟩
      exact ⟨k, hk, hy_le.trans_lt hlt⟩
    exact (measureReal_mono hsub_ev).trans (hb₁_bound ⟨y, hy_mem⟩ n hn)
  have hinf_bound : ∀ x > 0, ∀ n ≥ 1,
      P.real {ω | ∃ k ≥ n, smallestConvexMEstimator h t₀ X k ω - m < -x} ≤
        Real.exp (-β₂ x * (n : ℝ)) := by
    intro x hx n hn
    simp only [β₂, hx, ↓reduceDIte]
    set y : ℝ := min x (x₀ / 2)
    have hy_mem : y ∈ Set.Ioo 0 x₀ :=
      ⟨lt_min hx (half_pos hx₀), (min_le_right _ _).trans_lt (half_lt_self hx₀)⟩
    have hy_le : y ≤ x := min_le_left _ _
    have hsub_ev : {ω | ∃ k ≥ n, smallestConvexMEstimator h t₀ X k ω - m < -x} ⊆
        {ω | ∃ k ≥ n, smallestConvexMEstimator h t₀ X k ω - m < -y} := by
      rintro ω ⟨k, hk, hlt⟩
      exact ⟨k, hk, by linarith⟩
    exact (measureReal_mono hsub_ev).trans (hb₂_bound ⟨y, hy_mem⟩ n hn)
  refine ⟨β₁, β₂, hβ₁_pos, hβ₂_pos, hsup_bound, hinf_bound, fun x hx n hn ↦ ?_⟩
  have hunion : {ω | ∃ k ≥ n, x < |smallestConvexMEstimator h t₀ X k ω - m|} ⊆
      {ω | ∃ k ≥ n, x < smallestConvexMEstimator h t₀ X k ω - m} ∪
        {ω | ∃ k ≥ n, smallestConvexMEstimator h t₀ X k ω - m < -x} := by
    rintro ω ⟨k, hk, hlt⟩
    rw [lt_abs] at hlt
    rcases hlt with h1 | h2
    · exact Or.inl ⟨k, hk, h1⟩
    · exact Or.inr ⟨k, hk, by linarith⟩
  calc P.real {ω | ∃ k ≥ n, x < |smallestConvexMEstimator h t₀ X k ω - m|}
      ≤ P.real {ω | ∃ k ≥ n, x < smallestConvexMEstimator h t₀ X k ω - m} +
          P.real {ω | ∃ k ≥ n, smallestConvexMEstimator h t₀ X k ω - m < -x} :=
        (measureReal_mono hunion).trans (measureReal_union_le _ _)
    _ ≤ Real.exp (-β₁ x * (n : ℝ)) + Real.exp (-β₂ x * (n : ℝ)) :=
        add_le_add (hsup_bound x hx n hn) (hinf_bound x hx n hn)
    _ ≤ Real.exp (-min (β₁ x) (β₂ x) * (n : ℝ)) + Real.exp (-min (β₁ x) (β₂ x) * (n : ℝ)) := by
        refine add_le_add (Real.exp_le_exp.mpr ?_) (Real.exp_le_exp.mpr ?_)
        · nlinarith [min_le_left (β₁ x) (β₂ x)]
        · nlinarith [min_le_right (β₁ x) (β₂ x)]
    _ = 2 * Real.exp (-min (β₁ x) (β₂ x) * (n : ℝ)) := by ring

/-- **Cramér–Chernoff exponential supremal bound under local MGF finiteness**
(Ferger `arXiv:2311.17623v1`, `(22)`, `(24)`–`(26)`): when `m` is the unique minimizer of `M`
and `D^+ h(X_1, m + x)` has a finite moment generating function in a neighborhood of `0` for all
`x ∈ [-x₀, x₀]`, there exists `β : ℝ → ℝ` with `β x > 0` for all `x > 0` such that
`P.real {ω | ∃ k ≥ n, x < |m̂_k - m|} ≤ 2 * exp(-β x * n)` for all `x > 0` and `n ≥ 1`. -/
theorem sup_abs_tail_bound_of_mgf
    {S Ω : Type*} [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
    {Q : Measure S} [IsProbabilityMeasure Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} (huniq : argminSet (criterionFun Q h t₀) = {m})
    {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddBelow (argminSet (empiricalCriterion h t₀ X k ω)))
    {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hmgf : ∀ x ∈ Set.Icc (-x₀) x₀, ∃ θ₀ > 0, ∀ θ ∈ Set.Ioo (-θ₀) θ₀,
      Integrable (fun s ↦ Real.exp (θ * rightDeriv (h s) (m + x))) Q) :
    ∃ β : ℝ → ℝ, (∀ x > 0, 0 < β x) ∧
      ∀ x > 0, ∀ n ≥ 1, P.real {ω | ∃ k ≥ n, x < |smallestConvexMEstimator h t₀ X k ω - m|} ≤
        2 * Real.exp (-β x * (n : ℝ)) := by
  obtain ⟨β₁, β₂, hβ₁, hβ₂, _, _, h_abs⟩ :=
    sup_and_inf_tail_bound_of_mgf hmeas hcvx hint huniq hX hindep hlaw hemp hx₀ hmgf
  exact ⟨fun x ↦ min (β₁ x) (β₂ x), fun x hx ↦ lt_min (hβ₁ x hx) (hβ₂ x hx), h_abs⟩

end ExponentialTailBounds


end Papers.arxiv_2311_17623
