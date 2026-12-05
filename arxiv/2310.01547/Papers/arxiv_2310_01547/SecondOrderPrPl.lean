module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhanshu Shekhar, Aaditya Ramdas, "On the
   near-optimality of betting confidence sets for bounded means", arXiv:2310.01547,
   https://arxiv.org/abs/2310.01547. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01547.LimitingWidth
public import Papers.arxiv_2310_01547.SecondOrderWidth

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Independence.Integration

/-!
# Second-Order Limiting Width of PrPl-EB (arXiv:2310.01547, §6.4 and Appendix G, Part 2)

Formalizes the second part of Proposition `prop:second-order-mpeb` from Shekhar and Ramdas (2023,
arXiv:2310.01547v1, Section 6.4 and Appendix G) under standard Lean axioms: for i.i.d. `[0, 1]`-
valued observations with positive variance `σ² = Var(X₀) > 0`, `α ∈ (0, 1]`, and first-order
limiting width `γ₁ = 2 σ √(2 log(2/α))`, the second-order width statistic of the predictable
plug-in empirical Bernstein (PrPl-EB) confidence interval satisfies
`secondOrderStat w γ₁ n ω = 4 log(2/α) / 3 + T_n ω + R_n ω`, where `T_n = prplSecondOrderT` is
integrable with mean `0` and `R_n = prplSecondOrderRem` converges to `0` in probability, for both
`prplBet` and `prplBetTrunc` (`c ∈ (0, 1)`).

## Source correspondence

* `prop:second-order-mpeb` (Part 2, PrPl-EB): `prplSecondOrderT`, `prplSecondOrderRem`,
  `integrable_prplSecondOrderT`, `integral_prplSecondOrderT_eq_zero`,
  `prop_second_order_prpl`, `prop_second_order_prpl_trunc`, `prop_second_order_prplCI_trunc`.
-/

public section

open scoped ENNReal NNReal Topology
open MeasureTheory Filter Finset ProbabilityTheory

namespace Papers.arxiv_2310_01547

/-! ### 1. Public definitions and measurability -/

/-- Zero-mean second-order fluctuation statistic
`T_n^(PrPl-EB) = (√(2 log(2/α)) / (σ √n)) ∑_{t < n} ((X_t - μ)² - σ²)`
for the PrPl-EB confidence interval (`prop:second-order-mpeb`). -/
noncomputable def prplSecondOrderT {Ω : Type*} (X : ℕ → Ω → ℝ) (μ σ α : ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  (Real.sqrt (2 * Real.log (2 / α)) / (σ * Real.sqrt n)) *
    ∑ t ∈ Finset.range n, ((X t ω - μ) ^ 2 - σ ^ 2)

lemma prplSecondOrderT_def {Ω : Type*} (X : ℕ → Ω → ℝ) (μ σ α : ℝ) (n : ℕ) (ω : Ω) :
    prplSecondOrderT X μ σ α n ω =
      (Real.sqrt (2 * Real.log (2 / α)) / (σ * Real.sqrt n)) *
        ∑ t ∈ Finset.range n, ((X t ω - μ) ^ 2 - σ ^ 2) := by rfl

/-- Second-order remainder `R_n` in the PrPl-EB expansion for a betting schedule `lam`. -/
noncomputable def prplSecondOrderRem {Ω : Type*} (X : ℕ → Ω → ℝ) (lam : ℕ → ℕ → Ω → ℝ)
    (μ σ α : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  secondOrderStat (fun k ω' ↦ prplWidth X (lam k) α k ω')
      (2 * σ * Real.sqrt (2 * Real.log (2 / α))) n ω -
    4 * Real.log (2 / α) / 3 - prplSecondOrderT X μ σ α n ω

lemma prplSecondOrderRem_def {Ω : Type*} (X : ℕ → Ω → ℝ) (lam : ℕ → ℕ → Ω → ℝ)
    (μ σ α : ℝ) (n : ℕ) (ω : Ω) :
    prplSecondOrderRem X lam μ σ α n ω =
      secondOrderStat (fun k ω' ↦ prplWidth X (lam k) α k ω')
          (2 * σ * Real.sqrt (2 * Real.log (2 / α))) n ω -
        4 * Real.log (2 / α) / 3 - prplSecondOrderT X μ σ α n ω := by rfl

theorem measurable_prplSecondOrderT {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (μ σ α : ℝ) (n : ℕ) :
    Measurable (prplSecondOrderT X μ σ α n) :=
  (funext fun ω ↦ prplSecondOrderT_def X μ σ α n ω : prplSecondOrderT X μ σ α n = _).symm ▸
    measurable_const.mul (Finset.measurable_sum _ fun t _ ↦
      (((hX t).sub_const μ).pow_const 2).sub_const _)

private lemma measurable_psiE_comp {Ω : Type*} {mΩ : MeasurableSpace Ω} {f : Ω → ℝ}
    (hf : Measurable f) : Measurable (fun ω ↦ psiE (f ω)) :=
  (funext fun ω ↦ psiE_def (f ω) : (fun ω ↦ psiE (f ω)) = _).symm ▸
    ((((measurable_const.sub hf).log).neg).sub hf).div_const 4

theorem measurable_prplSecondOrderRem_of {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) {lam : ℕ → ℕ → Ω → ℝ}
    (hlam : ∀ k t, Measurable (lam k t)) (μ σ α : ℝ) (n : ℕ) :
    Measurable (prplSecondOrderRem X lam μ σ α n) := by
  have hw : Measurable (prplWidth X (lam n) α n) :=
    (funext fun ω ↦ prplWidth_def X (lam n) α n ω : prplWidth X (lam n) α n = _).symm ▸
      (measurable_const.mul (measurable_const.add (measurable_const.mul
        (Finset.measurable_sum _ fun t _ ↦ (measurable_psiE_comp (hlam n t)).mul (((hX t).sub
          ((stronglyMeasurable_sampleMeanPrefix hX t).measurable.mono
            ((prefixFiltration X hX).le t) le_rfl)).pow_const 2))))).div
        (Finset.measurable_sum _ fun t _ ↦ hlam n t)
  exact (funext fun ω ↦ by rw [prplSecondOrderRem_def, secondOrderStat_def] :
      prplSecondOrderRem X lam μ σ α n = _).symm ▸
    ((measurable_const.mul (hw.sub_const _)).sub_const _).sub
      (measurable_prplSecondOrderT hX μ σ α n)

/-! ### 2. Analytic, Cesàro, and convergence-in-probability helpers -/

private lemma abs_sum_range_le {n : ℕ} {f : ℕ → ℝ} {C : ℝ} (hf : ∀ i < n, |f i| ≤ C) :
    |∑ i ∈ Finset.range n, f i| ≤ (n : ℝ) * C :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i hi ↦
    hf i (Finset.mem_range.mp hi) : _ ≤ ∑ _i ∈ Finset.range n, C).trans_eq (by simp))

private lemma four_mul_psiE_cubic_bounds {lam c : ℝ} (h0 : 0 ≤ lam) (hc_le : lam ≤ c)
    (hc1 : c < 1) :
    0 ≤ 4 * psiE lam - lam ^ 2 / 2 - lam ^ 3 / 3 ∧
      4 * psiE lam - lam ^ 2 / 2 - lam ^ 3 / 3 ≤ lam ^ 4 / (4 * (1 - c)) := by
  have hc1_pos : 0 < 1 - c := sub_pos.mpr hc1
  let h : ℝ → ℝ := fun t ↦ -Real.log (1 - t) - t - t ^ 2 / 2 - t ^ 3 / 3
  have hh' : ∀ t < 1, HasDerivAt h (t ^ 3 / (1 - t)) t := fun t ht ↦ by
    have ht1 : 1 - t ≠ 0 := sub_ne_zero.mpr ht.ne'
    refine (((((((hasDerivAt_id t).const_sub 1).log ht1).neg).fun_sub (hasDerivAt_id t)).fun_sub
      (by simpa using (hasDerivAt_pow 2 t).div_const 2)).fun_sub
      (by simpa using (hasDerivAt_pow 3 t).div_const 3)).congr_deriv ?_
    simp only [id_eq]; field_simp [ht1]; ring
  rw [show 4 * psiE lam - lam ^ 2 / 2 - lam ^ 3 / 3 = h lam by rw [psiE_def]; dsimp [h]; ring]
  refine ⟨?_, ?_⟩
  · have hmono : MonotoneOn h (Set.Icc 0 lam) := monotoneOn_of_deriv_nonneg (convex_Icc 0 lam)
      (fun t ht ↦ (hh' t (((Set.mem_Icc.mp ht).2.trans hc_le).trans_lt hc1)).continuousAt
        |>.continuousWithinAt)
      (fun t ht ↦ (hh' t (((Set.mem_Icc.mp (interior_subset ht)).2.trans hc_le).trans_lt hc1))
        |>.differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        have ht1 : t < 1 := ((Set.mem_Ioo.mp ht).2.le.trans hc_le).trans_lt hc1
        rw [(hh' t ht1).deriv]
        exact div_nonneg (pow_nonneg (Set.mem_Ioo.mp ht).1.le 3) (sub_pos.mpr ht1).le)
    exact (show h 0 = 0 by simp [h]) ▸ hmono ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩ h0
  · let g : ℝ → ℝ := fun t ↦ t ^ 4 / (4 * (1 - c)) - h t
    have hg' : ∀ t ∈ Set.Icc (0 : ℝ) lam, HasDerivAt g (t ^ 3 / (1 - c) - t ^ 3 / (1 - t)) t :=
      fun t ht ↦ (((hasDerivAt_pow 4 t).div_const (4 * (1 - c))).congr_deriv (by
        field_simp [hc1_pos.ne']; ring)).fun_sub
        (hh' t (((Set.mem_Icc.mp ht).2.trans hc_le).trans_lt hc1))
    have hmono : MonotoneOn g (Set.Icc 0 lam) := monotoneOn_of_deriv_nonneg (convex_Icc 0 lam)
      (fun t ht ↦ (hg' t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg' t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht; rw [(hg' t (Set.Ioo_subset_Icc_self ht)).deriv, sub_nonneg]
        exact div_le_div_of_nonneg_left (pow_nonneg (Set.mem_Ioo.mp ht).1.le 3) hc1_pos
          (by linarith [(Set.mem_Ioo.mp ht).2, hc_le]))
    have hg := (show g 0 = 0 by simp [g, h]) ▸ hmono ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩ h0
    dsimp [g] at hg; linarith

private lemma harmonic_sum_le {n : ℕ} (hn : 1 ≤ n) :
    ∑ t ∈ Finset.Ico 1 (n + 1), (1 : ℝ) / t ≤ 1 + Real.log n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top (by omega)]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
    rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
    have hstep : -(1 / ((k : ℝ) + 1)) = (k : ℝ) / ((k : ℝ) + 1) - 1 := by
      field_simp [hk1_pos.ne']; ring
    push_cast; linarith

private lemma tendsto_one_add_log_sq_div_sqrt :
    Tendsto (fun n : ℕ ↦ (1 + Real.log n) ^ 2 / Real.sqrt n) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)) :
      Tendsto (fun n : ℕ ↦ (81 : ℝ) / Real.sqrt (Real.sqrt n)) atTop (𝓝 0))
    (Eventually.of_forall fun n ↦ div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
    (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  let y : ℝ := Real.sqrt (Real.sqrt (Real.sqrt n))
  have hy1 : 1 ≤ y :=
    Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hn1))
  have hy_pos : 0 < y := by linarith
  have h2 : Real.sqrt (Real.sqrt n) = y ^ 2 := (Real.sq_sqrt (Real.sqrt_nonneg _)).symm
  have h4 : Real.sqrt n = y ^ 4 := by
    rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, ← h2, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have h8 : y ^ 8 = (n : ℝ) := by
    rw [show y ^ 8 = (y ^ 4) ^ 2 by ring, ← h4, Real.sq_sqrt (by linarith)]
  have hlog : Real.log n ≤ 8 * y := by
    have h1 : Real.log (n : ℝ) = 8 * Real.log y := by rw [← h8, Real.log_pow]; norm_num
    linarith [Real.log_le_sub_one_of_pos hy_pos]
  have hlog_nn : 0 ≤ 1 + Real.log n := by linarith [Real.log_nonneg hn1]
  rw [h2, h4, show 81 / y ^ 2 = 81 * y ^ 2 / y ^ 4 by field_simp [hy_pos.ne']]
  exact div_le_div_of_nonneg_right (by nlinarith) (pow_nonneg hy_pos.le 4)

private lemma weighted_cesaro_bdd_zero {d ε : ℕ → ℝ} (hd0 : ∀ t, 0 ≤ d t) (hd1 : ∀ t, d t ≤ 1)
    (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (∑ t ∈ Finset.range n, d t * ε t) / n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hε ⊢; intro δ hδ
  obtain ⟨N, hN⟩ := hε (δ / 2) (half_pos hδ)
  let M : ℝ := ∑ t ∈ Finset.range N, |d t * ε t|
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * M / δ)
  refine ⟨max N (max K 1), fun n hn ↦ ?_⟩
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hnK : K ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn_pos : (0 : ℝ) < n :=
    Nat.cast_pos.mpr ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hn_pos]
  have hbound : |∑ t ∈ Finset.range n, d t * ε t| ≤ M + n * (δ / 2) := calc
    |∑ t ∈ Finset.range n, d t * ε t|
      ≤ ∑ t ∈ Finset.range n, |d t * ε t| := Finset.abs_sum_le_sum_abs _ _
    _ = M + ∑ t ∈ Finset.Ico N n, |d t * ε t| := (Finset.sum_range_add_sum_Ico _ hnN).symm
    _ ≤ M + ∑ _t ∈ Finset.Ico N n, (δ / 2) := by
        gcongr with t ht
        rw [abs_mul, abs_of_nonneg (hd0 t)]
        exact (mul_le_mul_of_nonneg_right (hd1 t) (abs_nonneg _)).trans (by
          simpa [Real.dist_eq] using (hN t (Finset.mem_Ico.mp ht).1).le)
    _ ≤ M + ∑ _t ∈ Finset.range n, (δ / 2) := by
        gcongr; exact fun _ ht ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2
    _ = M + n * (δ / 2) := by simp
  have h1 : M / n < δ / 2 := by
    rw [div_lt_iff₀ hn_pos]
    linarith [(div_lt_iff₀ hδ).mp (lt_of_lt_of_le hK (Nat.cast_le.mpr hnK))]
  exact (div_le_div_of_nonneg_right hbound hn_pos.le).trans_lt (by
    rw [show (M + n * (δ / 2)) / n = M / n + δ / 2 by field_simp [hn_pos.ne']]; linarith)

private lemma prob_zero_of_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {f : ℕ → Ω → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) P)
    (hae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ f n ω) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |f n ω|}) atTop (𝓝 0) := fun ε hε ↦ by
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendstoInMeasure_of_tendsto_ae hf hae (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε))
  rw [ENNReal.toReal_zero] at h2
  refine h2.congr fun n ↦ ?_
  dsimp only [Function.comp_def]; rw [Measure.real]; congr 2; ext ω
  simp only [Set.mem_ofPred_eq, edist_dist, Real.dist_eq, sub_zero,
    ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)]

private lemma prob_zero_add {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {f g : ℕ → Ω → ℝ}
    (hf : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |f n ω|}) atTop (𝓝 0))
    (hg : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |g n ω|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |f n ω + g n ω|}) atTop (𝓝 0) := fun ε hε ↦
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (hf (ε / 2) (half_pos hε)).add (hg (ε / 2) (half_pos hε)))
    (fun _ ↦ measureReal_nonneg) fun n ↦ (measureReal_mono (fun ω hω ↦ by
      by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
      change ε ≤ |f n ω + g n ω| at hω; linarith [abs_add_le (f n ω) (g n ω)])
      (measure_ne_top P _)).trans (measureReal_union_le _ _)

private lemma prob_zero_mul_of_ae_tendsto {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {A V : ℕ → Ω → ℝ} {c : ℝ}
    (hA_sm : ∀ n, AEStronglyMeasurable (A n) P)
    (hA_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ A n ω) atTop (𝓝 c))
    (hV : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |V n ω|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |A n ω * V n ω|}) atTop (𝓝 0) := fun ε hε ↦ by
  let M : ℝ := |c| + 1
  have hM : 0 < M := by positivity
  have hA_prob := prob_zero_of_ae (f := fun n ω ↦ A n ω - c)
    (fun n ↦ (hA_sm n).sub aestronglyMeasurable_const)
    (hA_ae.mono fun _ hω ↦ by simpa [sub_self] using hω.sub_const c) 1 zero_lt_one
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hA_prob.add (hV (ε / M) (div_pos hε hM)))
    (fun _ ↦ measureReal_nonneg) fun n ↦ (measureReal_mono (fun ω hω ↦ by
      by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
      have hA_le : |A n ω| ≤ M := by
        have := abs_add_le (A n ω - c) c; rw [sub_add_cancel] at this; dsimp [M]; linarith
      have hmul : |A n ω * V n ω| < ε := by
        rw [abs_mul]
        exact ((mul_le_mul_of_nonneg_right hA_le (abs_nonneg _)).trans_lt
          (mul_lt_mul_of_pos_left hnot.2 hM)).trans_eq (mul_div_cancel₀ ε hM.ne')
      change ε ≤ |A n ω * V n ω| at hω; linarith) (measure_ne_top P _)).trans
    (measureReal_union_le _ _)

private lemma prob_zero_mul_of_l2_bdd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {U T : ℕ → Ω → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hU : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |U n ω|}) atTop (𝓝 0))
    (hT_int : ∀ n, Integrable (fun ω ↦ (T n ω) ^ 2) P)
    (hT_bdd : ∀ n, ∫ ω, (T n ω) ^ 2 ∂P ≤ C) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |U n ω * T n ω|}) atTop (𝓝 0) := fun ε hε ↦ by
  rw [Metric.tendsto_atTop]; intro η hη
  let M : ℝ := Real.sqrt (2 * (C + 1) / η)
  have hM_sq : M ^ 2 = 2 * (C + 1) / η := Real.sq_sqrt (by positivity)
  have hM_pos : 0 < M := Real.sqrt_pos.mpr (by positivity)
  have htail_T : C / M ^ 2 < η / 2 := by
    rw [hM_sq, div_div_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]; nlinarith
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hU (ε / M) (div_pos hε hM_pos)) (η / 2) (half_pos hη)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hsub : {ω | ε ≤ |U n ω * T n ω|} ⊆ {ω | M ≤ |T n ω|} ∪ {ω | ε / M ≤ |U n ω|} := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have hmul : |U n ω * T n ω| < ε := by
      rw [abs_mul]
      exact ((mul_le_mul_of_nonneg_left hnot.1.le (abs_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_right hnot.2 hM_pos)).trans_eq (div_mul_cancel₀ ε hM_pos.ne')
    change ε ≤ |U n ω * T n ω| at hω; linarith
  have hT_prob : P.real {ω | M ≤ |T n ω|} ≤ C / M ^ 2 :=
    (measureReal_mono (fun ω hω ↦ by
      change M ≤ |T n ω| at hω; simpa [sq_abs] using pow_le_pow_left₀ hM_pos.le hω 2)
      (measure_ne_top P _)).trans (((le_div_iff₀' (sq_pos_of_pos hM_pos)).mpr
        (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _) (hT_int n)
          (M ^ 2))).trans (div_le_div_of_nonneg_right (hT_bdd n) (sq_nonneg M)))
  have hU_prob : P.real {ω | ε / M ≤ |U n ω|} < η / 2 := by
    have := hN n hn; rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at this
  linarith [(measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)]

/-! ### 3. Boundedness helpers, martingale orthogonality, and `L²` bounds -/

private lemma integrable_of_ae_abs_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ℝ} (hf : Measurable f) {C : ℝ}
    (hb : ∀ᵐ ω ∂P, |f ω| ≤ C) : Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable C (hb.mono fun _ h ↦ by rwa [Real.norm_eq_abs])

private lemma integrable_sq_of_ae_abs_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ℝ} (hf : Measurable f) {C : ℝ}
    (hb : ∀ᵐ ω ∂P, |f ω| ≤ C) : Integrable (fun ω ↦ (f ω) ^ 2) P :=
  integrable_of_ae_abs_le (hf.pow_const 2) (hb.mono fun _ h ↦ by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2)

private lemma ae_bounds_of_Icc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ k, Measurable (X k)) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX01 : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1) :
    (∀ k, ∀ᵐ ω ∂P, |X k ω - ∫ x, X 0 x ∂P| ≤ 1) ∧
    (∀ k, ∀ᵐ ω ∂P, |(X k ω - ∫ x, X 0 x ∂P) ^ 2 - variance (X 0) P| ≤ 1) ∧
    (∀ k, ∀ᵐ ω ∂P, |(∫ x, X 0 x ∂P) - sampleMeanPrefix X k ω| ≤ 1) ∧
    (∀ k, ∫ ω, (X k ω - ∫ x, X 0 x ∂P) ∂P = 0) ∧
    (∀ k, ∫ ω, ((X k ω - ∫ x, X 0 x ∂P) ^ 2 - variance (X 0) P) ∂P = 0) ∧
    variance (X 0) P ≤ 1 := by
  have hμ := integral_mem_Icc_of_ae_mem_Icc (hX 0) (hX01 0)
  have hsub : ∀ k, ∀ᵐ ω ∂P, |X k ω - ∫ x, X 0 x ∂P| ≤ 1 := fun k ↦
    (hX01 k).mono fun ω hω ↦ abs_le.mpr ⟨by linarith [hω.1, hμ.2], by linarith [hω.2, hμ.1]⟩
  have hsq_int : ∀ k, Integrable (fun ω ↦ (X k ω - ∫ x, X 0 x ∂P) ^ 2) P := fun k ↦
    integrable_sq_of_ae_abs_le ((hX k).sub_const _) (hsub k)
  have hvar_eq : variance (X 0) P = ∫ ω, (X 0 ω - ∫ x, X 0 x ∂P) ^ 2 ∂P :=
    variance_eq_integral (hX 0).aemeasurable
  have hσ2_le : variance (X 0) P ≤ 1 := hvar_eq ▸ by
    simpa [integral_const, probReal_univ] using
      integral_mono_ae (hsq_int 0) (integrable_const 1) ((hsub 0).mono fun ω hω ↦ by
        dsimp only; rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hω)
  refine ⟨hsub, fun k ↦ (hsub k).mono fun ω hω ↦ ?_,
    fun k ↦ (ae_all_iff.mpr hX01).mono fun ω hω ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, hσ2_le⟩
  · have hsq1 : (X k ω - ∫ x, X 0 x ∂P) ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hω
    exact abs_le.mpr ⟨by linarith [sq_nonneg (X k ω - ∫ x, X 0 x ∂P)],
      by linarith [variance_nonneg (X 0) P]⟩
  · have hm := sampleMeanPrefix_mem_Icc hω k
    exact abs_le.mpr ⟨by linarith [hμ.1, hm.2], by linarith [hμ.2, hm.1]⟩
  · have hint : Integrable (X k) P := integrable_of_ae_abs_le (hX k)
      ((hX01 k).mono fun ω hω ↦ by rw [abs_of_nonneg hω.1]; exact hω.2)
    rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul,
      (hident k).integral_eq, sub_self]
  · have hcomp : ∫ ω, (X k ω - ∫ x, X 0 x ∂P) ^ 2 ∂P = ∫ ω, (X 0 ω - ∫ x, X 0 x ∂P) ^ 2 ∂P :=
      ((hident k).comp (u := fun x ↦ (x - ∫ x, X 0 x ∂P) ^ 2)
        ((measurable_id.sub_const _).pow_const 2)).integral_eq
    rw [integral_sub (hsq_int k) (integrable_const _), integral_const, probReal_univ, one_smul,
      hcomp, ← hvar_eq, sub_self]

private lemma integral_sq_martingale_sum_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (g : ℝ → ℝ) (hg : Measurable g) (hg_bdd : ∀ k, ∀ᵐ ω ∂P, |g (X k ω)| ≤ 1)
    (hg_zero : ∀ k, ∫ ω, g (X k ω) ∂P = 0)
    (U : ℕ → Ω → ℝ) (hU_m : ∀ k, Measurable[prefixFiltration X hX k] (U k))
    {C : ℝ} (hC : 0 ≤ C) (hU_bdd : ∀ k, ∀ᵐ ω ∂P, |U k ω| ≤ C) (n : ℕ) :
    ∫ ω, (∑ t ∈ Finset.range n, g (X t ω) * U t ω) ^ 2 ∂P ≤
      ∑ t ∈ Finset.range n, ∫ ω, (U t ω) ^ 2 ∂P := by
  set ℱ := prefixFiltration X hX
  let a : ℕ → Ω → ℝ := fun t ω ↦ g (X t ω) * U t ω
  have ha_m : ∀ t, Measurable (a t) := fun t ↦
    (hg.comp (hX t)).mul ((hU_m t).mono (ℱ.le t) le_rfl)
  have ha_bdd : ∀ t, ∀ᵐ ω ∂P, |a t ω| ≤ C := fun t ↦ by
    filter_upwards [hg_bdd t, hU_bdd t] with ω h1 h2
    dsimp only [a]; rw [abs_mul]; nlinarith [abs_nonneg (g (X t ω)), abs_nonneg (U t ω)]
  have hprod_int : ∀ s t, Integrable (fun ω ↦ a s ω * a t ω) P := fun s t ↦
    integrable_of_ae_abs_le ((ha_m s).mul (ha_m t)) (by
      filter_upwards [ha_bdd s, ha_bdd t] with ω hs ht
      rw [abs_mul]; exact mul_le_mul hs ht (abs_nonneg _) hC)
  have hcross : ∀ s t, s < t → ∫ ω, a s ω * a t ω ∂P = 0 := fun s t hst ↦ by
    let F : Ω → ℝ := fun ω ↦ a s ω * U t ω
    have hF_m : Measurable[ℱ t] F :=
      ((hg.comp (measurable_prefixFiltration_of_lt X hX hst)).mul
        ((hU_m s).mono (ℱ.mono hst.le) le_rfl)).mul (hU_m t)
    have hind : IndepFun F (fun ω ↦ g (X t ω)) P :=
      indep_of_indep_of_le_right
        (indep_of_indep_of_le_left (hindep.indep_prefixFiltration hX t) hF_m.comap_le)
        (hg.comp (Measurable.of_comap_le le_rfl)).comap_le
    have hmul : ∫ ω, F ω * g (X t ω) ∂P = (∫ ω, F ω ∂P) * ∫ ω, g (X t ω) ∂P := by
      simpa only [Pi.mul_apply] using hind.integral_mul_eq_mul_integral
        (hF_m.mono (ℱ.le t) le_rfl).aestronglyMeasurable (hg.comp (hX t)).aestronglyMeasurable
    rw [show (fun ω ↦ a s ω * a t ω) = fun ω ↦ F ω * g (X t ω) by ext ω; dsimp only [a, F]; ring,
      hmul, hg_zero t, mul_zero]
  have hdiag : ∫ ω, (∑ t ∈ Finset.range n, a t ω) ^ 2 ∂P =
      ∑ s ∈ Finset.range n, ∫ ω, (a s ω) ^ 2 ∂P := by
    rw [show (fun ω ↦ (∑ t ∈ Finset.range n, a t ω) ^ 2) =
        fun ω ↦ ∑ s ∈ Finset.range n, ∑ t ∈ Finset.range n, a s ω * a t ω by
        ext ω; rw [sq, Finset.sum_mul_sum],
      integral_finsetSum _ fun s _ ↦ integrable_finsetSum _ fun t _ ↦ hprod_int s t]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [integral_finsetSum _ fun t _ ↦ hprod_int s t,
      Finset.sum_eq_single s (fun t _ hts ↦ ?_) (fun h ↦ absurd hs h)]
    · simp_rw [← sq]
    · rcases lt_or_gt_of_ne hts with hlt | hgt
      · rw [show (fun ω ↦ a s ω * a t ω) = fun ω ↦ a t ω * a s ω by ext ω; ring]
        exact hcross t s hlt
      · exact hcross s t hgt
  rw [hdiag]; refine Finset.sum_le_sum fun t _ ↦ integral_mono_ae
    (integrable_sq_of_ae_abs_le (ha_m t) (ha_bdd t))
    (integrable_sq_of_ae_abs_le ((hU_m t).mono (ℱ.le t) le_rfl) (hU_bdd t))
    ((hg_bdd t).mono fun ω hg1 ↦ by
      dsimp only [a]; rw [mul_pow]
      have hgsq : g (X t ω) ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hg1
      nlinarith [sq_nonneg (U t ω)])

private lemma prob_zero_martingale_avg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (g : ℝ → ℝ) (hg : Measurable g) (hg_bdd : ∀ k, ∀ᵐ ω ∂P, |g (X k ω)| ≤ 1)
    (hg_zero : ∀ k, ∫ ω, g (X k ω) ∂P = 0)
    (U : ℕ → Ω → ℝ) (hU_m : ∀ k, Measurable[prefixFiltration X hX k] (U k))
    {C : ℝ} (hC : 0 ≤ C) (hU_bdd : ∀ k, ∀ᵐ ω ∂P, |U k ω| ≤ C)
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (hle : ∀ (n : ℕ), 1 ≤ n → (1 / (n : ℝ)) * ∑ t ∈ Finset.range n, ∫ ω, (U t ω) ^ 2 ∂P ≤ b n) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      |(1 / Real.sqrt n) * ∑ t ∈ Finset.range n, g (X t ω) * U t ω|}) atTop (𝓝 0) := fun ε hε ↦ by
  have hint : ∀ (n : ℕ), Integrable (fun ω ↦
      ((1 / Real.sqrt n) * ∑ t ∈ Finset.range n, g (X t ω) * U t ω) ^ 2) P := fun n ↦
    integrable_sq_of_ae_abs_le (C := (1 / Real.sqrt n) * ((n : ℝ) * C))
      (measurable_const.mul (Finset.measurable_sum _ fun t _ ↦
        (hg.comp (hX t)).mul ((hU_m t).mono ((prefixFiltration X hX).le t) le_rfl))) (by
      filter_upwards [ae_all_iff.mpr hg_bdd, ae_all_iff.mpr hU_bdd] with ω h1 h2
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (abs_sum_range_le fun t _ ↦ by
        rw [abs_mul]; nlinarith [h1 t, h2 t, abs_nonneg (g (X t ω)), abs_nonneg (U t ω)])
        (by positivity))
  have hl2 : Tendsto (fun n : ℕ ↦ ∫ ω,
      ((1 / Real.sqrt n) * ∑ t ∈ Finset.range n, g (X t ω) * U t ω) ^ 2 ∂P) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [show (fun ω ↦ ((1 / Real.sqrt n) * ∑ t ∈ Finset.range n, g (X t ω) * U t ω) ^ 2) =
        fun ω ↦ (1 / (n : ℝ)) * (∑ t ∈ Finset.range n, g (X t ω) * U t ω) ^ 2 by
        ext ω; rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hn_pos.le], integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (integral_sq_martingale_sum_le hX hindep g hg hg_bdd hg_zero
      U hU_m hC hU_bdd n) (by positivity)).trans (hle n hn)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hl2.div_const (ε ^ 2)) (fun _ ↦ measureReal_nonneg) fun n ↦
    (measureReal_mono (fun ω hω ↦ by
      change ε ≤ |(1 / Real.sqrt n) * ∑ t ∈ Finset.range n, g (X t ω) * U t ω| at hω
      simpa only [Set.mem_ofPred_eq, sq_abs] using pow_le_pow_left₀ hε.le hω 2)
      (measure_ne_top P _)).trans ((le_div_iff₀' (sq_pos_of_pos hε)).mpr
        (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _) (hint n)
          (ε ^ 2)))

private lemma prob_zero_nonneg_avg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : ℕ → Ω → ℝ}
    (hf_nn : ∀ t ω, 0 ≤ f t ω) (hf_int : ∀ t, Integrable (f t) P)
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (hle : ∀ (n : ℕ), 1 ≤ n → (1 / Real.sqrt n) * ∑ t ∈ Finset.range n, ∫ ω, f t ω ∂P ≤ b n) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      |(1 / Real.sqrt n) * ∑ t ∈ Finset.range n, f t ω|}) atTop (𝓝 0) := fun ε hε ↦ by
  have hnn : ∀ (n : ℕ) ω, 0 ≤ (1 / Real.sqrt n) * ∑ t ∈ Finset.range n, f t ω := fun _ _ ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ hf_nn t _)
  have hint : ∀ (n : ℕ), Integrable (fun ω ↦ |(1 / Real.sqrt n) * ∑ t ∈ Finset.range n, f t ω|) P :=
    fun n ↦ ((integrable_finsetSum _ fun t _ ↦ hf_int t).const_mul _).congr
      (Eventually.of_forall fun ω ↦ (abs_of_nonneg (hnn n ω)).symm)
  have hl1 : Tendsto (fun n : ℕ ↦ ∫ ω, |(1 / Real.sqrt n) * ∑ t ∈ Finset.range n, f t ω| ∂P)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
      (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    rw [show (fun ω ↦ |(1 / Real.sqrt n) * ∑ t ∈ Finset.range n, f t ω|) =
        fun ω ↦ (1 / Real.sqrt n) * ∑ t ∈ Finset.range n, f t ω from
        funext fun ω ↦ abs_of_nonneg (hnn n ω),
      integral_const_mul, integral_finsetSum _ fun t _ ↦ hf_int t]
    exact hle n hn
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hl1.div_const ε) (fun _ ↦ measureReal_nonneg) fun n ↦ (le_div_iff₀' hε).mpr
      (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _) (hint n) ε)

private lemma sum_integral_sq_sub_sampleMeanPrefix_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX01 : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) :
    ∑ t ∈ Finset.range n, ∫ ω, ((∫ x, X 0 x ∂P) - sampleMeanPrefix X t ω) ^ 2 ∂P ≤
      2 + Real.log n := by
  obtain ⟨hsub, _, _, hY0, _, _⟩ := ae_bounds_of_Icc hX hident hX01
  set μ : ℝ := ∫ x, X 0 x ∂P
  rw [← Finset.sum_range_add_sum_Ico _ hn, Finset.range_one, Finset.sum_singleton]
  have h0 : ∫ ω, (μ - sampleMeanPrefix X 0 ω) ^ 2 ∂P ≤ 1 := by
    have hμ := integral_mem_Icc_of_ae_mem_Icc (hX 0) (hX01 0)
    simp only [sampleMeanPrefix_zero, sub_zero, integral_const, probReal_univ, one_smul]
    nlinarith [hμ.1, hμ.2]
  have htail : ∑ t ∈ Finset.Ico 1 n, ∫ ω, (μ - sampleMeanPrefix X t ω) ^ 2 ∂P ≤ 1 + Real.log n :=
    ((Finset.sum_le_sum fun t ht ↦ by
      have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (Finset.mem_Ico.mp ht).1
      rw [show (fun ω ↦ (μ - sampleMeanPrefix X t ω) ^ 2) =
          fun ω ↦ (1 / (t : ℝ) ^ 2) * (∑ i ∈ Finset.range t, (X i ω - μ)) ^ 2 by
          ext ω; rw [sampleMeanPrefix_apply, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul]; field_simp [ht_pos.ne']; ring, integral_const_mul]
      have hle := integral_sq_martingale_sum_le hX hindep (fun x ↦ x - μ)
        (measurable_id.sub_const μ) hsub hY0 (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ measurable_const)
        zero_le_one (fun _ ↦ Eventually.of_forall fun _ ↦ by norm_num) t
      simp only [one_pow, integral_const, probReal_univ, one_smul, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one] at hle
      exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq
        (by field_simp [ht_pos.ne'])).trans
      (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Ico_subset_Ico le_rfl (Nat.le_succ n)) fun _ _ _ ↦ by positivity)).trans
      (harmonic_sum_le hn)
  linarith

private lemma ae_abs_predVar_sub_le_two {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ k, Measurable (X k)) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX01 : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) :
    ∀ᵐ ω ∂P, |predVar X t ω - variance (X 0) P| ≤ 2 := by
  obtain ⟨_, _, _, _, _, hσ2_le⟩ := ae_bounds_of_Icc hX hident hX01
  have hσ2_nn : 0 ≤ variance (X 0) P := variance_nonneg (X 0) P
  refine (ae_all_iff.mpr hX01).mono fun ω hω ↦ abs_le.mpr ⟨by linarith [predVar_pos X t ω], ?_⟩
  rcases t.eq_zero_or_pos with rfl | ht
  · rw [predVar_zero]; linarith
  · rw [predVar_def, ite_eq_right_iff.mpr (by omega)]
    have hsum : ∑ i ∈ Finset.range t, (X i ω - sampleMeanPrefix X i ω) ^ 2 ≤ (t : ℝ) := by
      have h1 := abs_sum_range_le (n := t) (f := fun i ↦ (X i ω - sampleMeanPrefix X i ω) ^ 2)
        (C := 1) fun i _ ↦ by
          have hm := sampleMeanPrefix_mem_Icc hω i
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_one₀ (abs_nonneg _)
            (abs_le.mpr ⟨by linarith [(hω i).1, hm.2], by linarith [(hω i).2, hm.1]⟩)
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), mul_one] at h1; exact h1
    have ht1 : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr ht
    have hle2 : (1 / 4 + ∑ i ∈ Finset.range t, (X i ω - sampleMeanPrefix X i ω) ^ 2) / t ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith

private lemma integral_sq_predVar_sub_variance {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX01 : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1) {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, (predVar X t ω - variance (X 0) P) ^ 2 ∂P ≤ 32 * (1 + Real.log t) / t := by
  obtain ⟨hsub, hZ_bdd, hμhat_bdd, hY0, hZ0, _⟩ := ae_bounds_of_Icc hX hident hX01
  set μ : ℝ := ∫ x, X 0 x ∂P
  set σ2 : ℝ := variance (X 0) P
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hμhat_m : ∀ i, Measurable (sampleMeanPrefix X i) := fun i ↦
    (stronglyMeasurable_sampleMeanPrefix hX i).measurable.mono ((prefixFiltration X hX).le i) le_rfl
  let A : Ω → ℝ := fun _ ↦ 1 / (4 * (t : ℝ))
  let B : Ω → ℝ := fun ω ↦ (1 / (t : ℝ)) * ∑ i ∈ Finset.range t, ((X i ω - μ) ^ 2 - σ2)
  let C : Ω → ℝ := fun ω ↦
    (2 / (t : ℝ)) * ∑ i ∈ Finset.range t, (X i ω - μ) * (μ - sampleMeanPrefix X i ω)
  let D : Ω → ℝ := fun ω ↦ (1 / (t : ℝ)) * ∑ i ∈ Finset.range t, (μ - sampleMeanPrefix X i ω) ^ 2
  have hdecomp : ∀ ω, predVar X t ω - σ2 = A ω + B ω + C ω + D ω := fun ω ↦ by
    rw [predVar_def, ite_eq_right_iff.mpr (by omega)]
    have hexp : ∑ i ∈ Finset.range t, (X i ω - sampleMeanPrefix X i ω) ^ 2 =
        (∑ i ∈ Finset.range t, ((X i ω - μ) ^ 2 - σ2)) + (t : ℝ) * σ2 +
          2 * ∑ i ∈ Finset.range t, (X i ω - μ) * (μ - sampleMeanPrefix X i ω) +
          ∑ i ∈ Finset.range t, (μ - sampleMeanPrefix X i ω) ^ 2 := by
      rw [show ∑ i ∈ Finset.range t, (X i ω - sampleMeanPrefix X i ω) ^ 2 =
          ∑ i ∈ Finset.range t, (((X i ω - μ) ^ 2 - σ2) + σ2 +
            2 * ((X i ω - μ) * (μ - sampleMeanPrefix X i ω)) +
            (μ - sampleMeanPrefix X i ω) ^ 2) from Finset.sum_congr rfl fun _ _ ↦ by ring,
        Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
    rw [hexp]; dsimp only [A, B, C, D]; field_simp [ht_pos.ne']; ring
  have hB_int : Integrable (fun ω ↦ (B ω) ^ 2) P := integrable_sq_of_ae_abs_le (C := 1)
    (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      (((hX i).sub_const μ).pow_const 2).sub_const σ2))
    ((ae_all_iff.mpr hZ_bdd).mono fun ω hω ↦ by
      dsimp only [B]; rw [abs_mul, abs_of_pos (div_pos one_pos ht_pos)]
      exact (mul_le_mul_of_nonneg_left (abs_sum_range_le fun i _ ↦ hω i)
        (by positivity)).trans_eq (by field_simp [ht_pos.ne']))
  have hC_int : Integrable (fun ω ↦ (C ω) ^ 2) P := integrable_sq_of_ae_abs_le (C := 2)
    (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      ((hX i).sub_const μ).mul (measurable_const.sub (hμhat_m i)))) (by
    filter_upwards [ae_all_iff.mpr hsub, ae_all_iff.mpr hμhat_bdd] with ω h1 h2
    dsimp only [C]; rw [abs_mul, abs_of_pos (div_pos two_pos ht_pos)]
    exact (mul_le_mul_of_nonneg_left (abs_sum_range_le (C := 1) fun i _ ↦ by
      rw [abs_mul]; nlinarith [h1 i, h2 i, abs_nonneg (X i ω - μ),
        abs_nonneg (μ - sampleMeanPrefix X i ω)]) (by positivity)).trans_eq
      (by field_simp [ht_pos.ne']))
  have hD_bdd : ∀ᵐ ω ∂P, 0 ≤ D ω ∧ D ω ≤ 1 := (ae_all_iff.mpr hμhat_bdd).mono fun ω hω ↦ by
    dsimp only [D]
    have hs := abs_sum_range_le (n := t) (f := fun i ↦ (μ - sampleMeanPrefix X i ω) ^ 2) (C := 1)
      fun i _ ↦ by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hω i)
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), mul_one] at hs
    exact ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by field_simp [ht_pos.ne'])⟩
  have hD_m : Measurable D := measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
    (measurable_const.sub (hμhat_m i)).pow_const 2)
  have hD_sq_int : Integrable (fun ω ↦ (D ω) ^ 2) P :=
    integrable_sq_of_ae_abs_le hD_m (hD_bdd.mono fun _ h ↦ by rw [abs_of_nonneg h.1]; exact h.2)
  have hA_le : ∫ ω, (A ω) ^ 2 ∂P ≤ 1 / (t : ℝ) := by
    simp only [A, integral_const, probReal_univ, one_smul, div_pow, one_pow, mul_pow]
    have ht1 : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr ht
    exact div_le_div_of_nonneg_left zero_le_one ht_pos (by nlinarith)
  have hB_le : ∫ ω, (B ω) ^ 2 ∂P ≤ 1 / (t : ℝ) := by
    rw [show (fun ω ↦ (B ω) ^ 2) = fun ω ↦
        (1 / (t : ℝ) ^ 2) * (∑ i ∈ Finset.range t, ((X i ω - μ) ^ 2 - σ2)) ^ 2 by
        ext ω; dsimp only [B]; ring, integral_const_mul]
    have hle := integral_sq_martingale_sum_le hX hindep (fun x ↦ (x - μ) ^ 2 - σ2)
      (((measurable_id.sub_const μ).pow_const 2).sub_const σ2) hZ_bdd hZ0
      (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ measurable_const) zero_le_one
      (fun _ ↦ Eventually.of_forall fun _ ↦ by norm_num) t
    simp only [one_pow, integral_const, probReal_univ, one_smul, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one] at hle
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by field_simp [ht_pos.ne'])
  have hC_le : ∫ ω, (C ω) ^ 2 ∂P ≤ 4 / (t : ℝ) := by
    rw [show (fun ω ↦ (C ω) ^ 2) = fun ω ↦ (4 / (t : ℝ) ^ 2) *
        (∑ i ∈ Finset.range t, (X i ω - μ) * (μ - sampleMeanPrefix X i ω)) ^ 2 by
        ext ω; dsimp only [C]; ring, integral_const_mul]
    have hsum1 : ∑ i ∈ Finset.range t, ∫ ω, (μ - sampleMeanPrefix X i ω) ^ 2 ∂P ≤ (t : ℝ) :=
      (Finset.sum_le_sum fun i _ ↦ by
        simpa [integral_const, probReal_univ] using
          integral_mono_ae (integrable_sq_of_ae_abs_le (measurable_const.sub (hμhat_m i))
            (hμhat_bdd i)) (integrable_const 1) ((hμhat_bdd i).mono fun _ h ↦ by
              dsimp only; rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h) :
        _ ≤ ∑ _i ∈ Finset.range t, (1 : ℝ)).trans_eq (by simp)
    have hle := (integral_sq_martingale_sum_le hX hindep (fun x ↦ x - μ) (measurable_id.sub_const μ)
      hsub hY0 (fun k ω ↦ μ - sampleMeanPrefix X k ω)
      (fun k ↦ measurable_const.sub (stronglyMeasurable_sampleMeanPrefix hX k).measurable)
      zero_le_one hμhat_bdd t).trans hsum1
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by field_simp [ht_pos.ne'])
  have hD_le : ∫ ω, (D ω) ^ 2 ∂P ≤ 2 * (1 + Real.log t) / (t : ℝ) := by
    have hle1 : ∫ ω, (D ω) ^ 2 ∂P ≤ ∫ ω, D ω ∂P := integral_mono_ae hD_sq_int
      (integrable_of_ae_abs_le hD_m (hD_bdd.mono fun _ h ↦ by rw [abs_of_nonneg h.1]; exact h.2))
      (hD_bdd.mono fun _ h ↦ by nlinarith)
    have hD_eq : ∫ ω, D ω ∂P = (1 / (t : ℝ)) *
        ∑ i ∈ Finset.range t, ∫ ω, (μ - sampleMeanPrefix X i ω) ^ 2 ∂P := by
      dsimp only [D]; rw [integral_const_mul]
      congr 1; exact integral_finsetSum _ fun i _ ↦
        integrable_sq_of_ae_abs_le (f := fun ω ↦ μ - sampleMeanPrefix X i ω)
          (measurable_const.sub (hμhat_m i)) (hμhat_bdd i)
    have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg (Nat.one_le_cast.mpr ht)
    exact (hle1.trans (hD_eq ▸ mul_le_mul_of_nonneg_left
      (sum_integral_sq_sub_sampleMeanPrefix_le hX hindep hident hX01 ht) (by positivity))).trans
      (by rw [show (1 / (t : ℝ)) * (2 + Real.log t) = (2 + Real.log t) / t by ring]
          exact div_le_div_of_nonneg_right (by linarith) ht_pos.le)
  have hA_int : Integrable (fun ω ↦ (A ω) ^ 2) P := by dsimp only [A]; exact integrable_const _
  have hmono : ∫ ω, (predVar X t ω - σ2) ^ 2 ∂P ≤
      ∫ ω, 4 * ((A ω) ^ 2 + (B ω) ^ 2 + (C ω) ^ 2 + (D ω) ^ 2) ∂P :=
    integral_mono (integrable_sq_of_ae_abs_le (((stronglyMeasurable_predVar hX t).measurable.mono
        ((prefixFiltration X hX).le t) le_rfl).sub_const σ2)
        (ae_abs_predVar_sub_le_two hX hident hX01 t))
      ((((hA_int.fun_add hB_int).fun_add hC_int).fun_add hD_sq_int).const_mul 4) fun ω ↦ by
      rw [hdecomp ω]
      nlinarith [sq_nonneg (A ω - B ω), sq_nonneg (A ω - C ω), sq_nonneg (A ω - D ω),
        sq_nonneg (B ω - C ω), sq_nonneg (B ω - D ω), sq_nonneg (C ω - D ω)]
  rw [integral_const_mul, integral_add ((hA_int.fun_add hB_int).fun_add hC_int) hD_sq_int,
    integral_add (hA_int.fun_add hB_int) hC_int, integral_add hA_int hB_int] at hmono
  have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg (Nat.one_le_cast.mpr ht)
  exact (show ∫ ω, (predVar X t ω - σ2) ^ 2 ∂P ≤ (32 + 8 * Real.log t) / t by
    linarith [show 4 * (1 / (t : ℝ) + 1 / t + 4 / t + 2 * (1 + Real.log t) / t) =
      (32 + 8 * Real.log t) / t by ring]).trans
    (div_le_div_of_nonneg_right (by linarith) ht_pos.le)

/-! ### 4. Integrability, zero mean, and `L²` bound of `prplSecondOrderT` -/

/-- `prplSecondOrderT` is integrable for every `n`. -/
theorem integrable_prplSecondOrderT {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ k, Measurable (X k)) (hX01 : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1)
    (μ σ α : ℝ) (n : ℕ) :
    Integrable (prplSecondOrderT X μ σ α n) P :=
  (funext fun ω ↦ prplSecondOrderT_def X μ σ α n ω : prplSecondOrderT X μ σ α n = _).symm ▸
    (integrable_finsetSum _ fun t _ ↦ (integrable_sq_of_ae_abs_le (C := 1 + |μ|)
      ((hX t).sub_const μ) ((hX01 t).mono fun ω hω ↦
        (abs_sub _ _).trans (by rw [abs_of_nonneg hω.1]; linarith [hω.2]))
      ).sub (integrable_const _)).const_mul _

/-- `prplSecondOrderT` has mean zero for every `n`. -/
theorem integral_prplSecondOrderT_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ k, Measurable (X k)) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX01 : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1) (α : ℝ) (n : ℕ) :
    ∫ ω, prplSecondOrderT X (∫ x, X 0 x ∂P) (Real.sqrt (variance (X 0) P)) α n ω ∂P = 0 := by
  obtain ⟨_, hZ_bdd, _, _, hZ0, _⟩ := ae_bounds_of_Icc hX hident hX01
  have hσ_sq : Real.sqrt (variance (X 0) P) ^ 2 = variance (X 0) P :=
    Real.sq_sqrt (variance_nonneg (X 0) P)
  rw [show prplSecondOrderT X (∫ x, X 0 x ∂P) (Real.sqrt (variance (X 0) P)) α n = fun ω ↦
      (Real.sqrt (2 * Real.log (2 / α)) / (Real.sqrt (variance (X 0) P) * Real.sqrt n)) *
        ∑ t ∈ Finset.range n, ((X t ω - ∫ x, X 0 x ∂P) ^ 2 - variance (X 0) P) from
      funext fun ω ↦ by rw [prplSecondOrderT_def, hσ_sq],
    integral_const_mul, integral_finsetSum _ fun t _ ↦
      integrable_of_ae_abs_le ((((hX t).sub_const _).pow_const 2).sub_const _) (hZ_bdd t),
    Finset.sum_eq_zero fun t _ ↦ hZ0 t, mul_zero]

private lemma integral_sq_prplSecondOrderT_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX01 : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1)
    (hvar : 0 < variance (X 0) P) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (n : ℕ) :
    Integrable (fun ω ↦
        (prplSecondOrderT X (∫ x, X 0 x ∂P) (Real.sqrt (variance (X 0) P)) α n ω) ^ 2) P ∧
      ∫ ω, (prplSecondOrderT X (∫ x, X 0 x ∂P) (Real.sqrt (variance (X 0) P)) α n ω) ^ 2 ∂P ≤
        2 * Real.log (2 / α) / variance (X 0) P := by
  obtain ⟨_, hZ_bdd, _, _, hZ0, _⟩ := ae_bounds_of_Icc hX hident hX01
  set μ : ℝ := ∫ x, X 0 x ∂P; set σ2 : ℝ := variance (X 0) P; set σ : ℝ := Real.sqrt σ2
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar
  have hσ_sq : σ ^ 2 = σ2 := Real.sq_sqrt hvar.le
  have hL_pos : 0 < 2 * Real.log (2 / α) :=
    mul_pos two_pos (Real.log_pos ((one_lt_div hα0).mpr (by linarith)))
  refine ⟨integrable_sq_of_ae_abs_le
    (C := Real.sqrt (2 * Real.log (2 / α)) / (σ * Real.sqrt n) * ((n : ℝ) * 1))
    (measurable_prplSecondOrderT hX μ σ α n)
    ((ae_all_iff.mpr hZ_bdd).mono fun ω hω ↦ by
      rw [prplSecondOrderT_def, hσ_sq, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (abs_sum_range_le fun t _ ↦ hω t) (by positivity)), ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · simp only [prplSecondOrderT_def, Nat.cast_zero, Real.sqrt_zero, mul_zero, div_zero,
      Finset.range_zero, Finset.sum_empty, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, integral_zero]
    positivity
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [show (fun ω ↦ (prplSecondOrderT X μ σ α n ω) ^ 2) = fun ω ↦
        (2 * Real.log (2 / α) / (σ2 * n)) *
          (∑ t ∈ Finset.range n, ((X t ω - μ) ^ 2 - σ2)) ^ 2 by
        ext ω; rw [prplSecondOrderT_def, hσ_sq, mul_pow, div_pow, mul_pow,
          Real.sq_sqrt hL_pos.le, hσ_sq, Real.sq_sqrt hn_pos.le], integral_const_mul]
    have hle := integral_sq_martingale_sum_le hX hindep (fun x ↦ (x - μ) ^ 2 - σ2)
      (((measurable_id.sub_const μ).pow_const 2).sub_const σ2) hZ_bdd hZ0
      (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ measurable_const) zero_le_one
      (fun _ ↦ Eventually.of_forall fun _ ↦ by norm_num) n
    simp only [one_pow, integral_const, probReal_univ, one_smul, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one] at hle
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq
      (by field_simp [hvar.ne', hn_pos.ne'])

/-! ### 5. Exact decomposition and convergence of the remainder terms -/

private lemma prpl_exact_decomp {Ω : Type*} {X : ℕ → Ω → ℝ} {α σ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    0 < (1 / Real.sqrt n) * ∑ t ∈ Finset.range n, prplBet X α n t ω ∧
      secondOrderStat (fun k ω' ↦ prplWidth X (prplBet X α k) α k ω')
          (2 * σ * Real.sqrt (2 * Real.log (2 / α))) n ω =
        (Real.sqrt n * ((2 * Real.log (2 / α) / n) * ∑ t ∈ Finset.range n,
          (((X t ω - sampleMeanPrefix X t ω) ^ 2 - σ ^ 2) / predVar X t ω +
            (σ / Real.sqrt (predVar X t ω) - 1) ^ 2))) /
          ((1 / Real.sqrt n) * ∑ t ∈ Finset.range n, prplBet X α n t ω) +
        (Real.sqrt n * (2 * ∑ t ∈ Finset.range n,
          (prplBet X α n t ω ^ 3 / 3) * (X t ω - sampleMeanPrefix X t ω) ^ 2)) /
          ((1 / Real.sqrt n) * ∑ t ∈ Finset.range n, prplBet X α n t ω) +
        (Real.sqrt n * (2 * ∑ t ∈ Finset.range n,
          (4 * psiE (prplBet X α n t ω) - prplBet X α n t ω ^ 2 / 2 -
            prplBet X α n t ω ^ 3 / 3) * (X t ω - sampleMeanPrefix X t ω) ^ 2)) /
          ((1 / Real.sqrt n) * ∑ t ∈ Finset.range n, prplBet X α n t ω) := by
  set L : ℝ := 2 * Real.log (2 / α); set γ₁ : ℝ := 2 * σ * Real.sqrt L
  set B : ℝ := (1 / Real.sqrt n) * ∑ t ∈ Finset.range n, prplBet X α n t ω
  set d : ℕ → ℝ := fun t ↦ (X t ω - sampleMeanPrefix X t ω) ^ 2
  have hL_pos : 0 < L := mul_pos two_pos (Real.log_pos ((one_lt_div hα0).mpr (by linarith)))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hB_pos : 0 < B := mul_pos (div_pos one_pos hsqrt_pos) (Finset.sum_pos (fun t _ ↦ by
    rw [prplBet_def]
    exact Real.sqrt_pos.mpr (div_pos hL_pos (mul_pos hn_pos (predVar_pos X t ω))))
    ⟨0, Finset.mem_range.mpr hn⟩)
  refine ⟨hB_pos, ?_⟩
  have hquad_sum : (L / n) * ∑ t ∈ Finset.range n,
      ((d t - σ ^ 2) / predVar X t ω + (σ / Real.sqrt (predVar X t ω) - 1) ^ 2) =
      (∑ t ∈ Finset.range n, prplBet X α n t ω ^ 2 * d t) + L - γ₁ * B := by
    have hterm : ∀ t ∈ Finset.range n,
        (L / n) * ((d t - σ ^ 2) / predVar X t ω + (σ / Real.sqrt (predVar X t ω) - 1) ^ 2) =
          prplBet X α n t ω ^ 2 * d t + L / n -
            (2 * σ * Real.sqrt L / Real.sqrt n) * prplBet X α n t ω := fun t _ ↦ by
      have hV_pos := predVar_pos X t ω
      have hV_sqrt_pos : 0 < Real.sqrt (predVar X t ω) := Real.sqrt_pos.mpr hV_pos
      rw [show prplBet X α n t ω ^ 2 = L / (n * predVar X t ω) by
            rw [prplBet_def, Real.sq_sqrt (div_nonneg hL_pos.le (mul_nonneg hn_pos.le hV_pos.le))],
          show prplBet X α n t ω = Real.sqrt L / (Real.sqrt n * Real.sqrt (predVar X t ω)) by
            rw [prplBet_def, Real.sqrt_div hL_pos.le, Real.sqrt_mul hn_pos.le]]
      field_simp [hn_pos.ne', hsqrt_pos.ne', hV_pos.ne', hV_sqrt_pos.ne']
      ring_nf; rw [Real.sq_sqrt hV_pos.le, Real.sq_sqrt hL_pos.le, Real.sq_sqrt hn_pos.le]; ring
    rw [Finset.mul_sum, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hn_pos.ne',
      ← Finset.mul_sum]
    dsimp only [γ₁, B]; ring
  have hpsi_split : 2 * (4 * ∑ t ∈ Finset.range n, psiE (prplBet X α n t ω) * d t) =
      (∑ t ∈ Finset.range n, prplBet X α n t ω ^ 2 * d t) +
        2 * ∑ t ∈ Finset.range n, (prplBet X α n t ω ^ 3 / 3) * d t +
        2 * ∑ t ∈ Finset.range n, (4 * psiE (prplBet X α n t ω) -
          prplBet X α n t ω ^ 2 / 2 - prplBet X α n t ω ^ 3 / 3) * d t := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hA_eq : 2 * (Real.log (2 / α) + 4 * ∑ t ∈ Finset.range n, psiE (prplBet X α n t ω) * d t) -
      γ₁ * B =
      (L / n) * ∑ t ∈ Finset.range n,
          ((d t - σ ^ 2) / predVar X t ω + (σ / Real.sqrt (predVar X t ω) - 1) ^ 2) +
        2 * ∑ t ∈ Finset.range n, (prplBet X α n t ω ^ 3 / 3) * d t +
        2 * ∑ t ∈ Finset.range n, (4 * psiE (prplBet X α n t ω) -
          prplBet X α n t ω ^ 2 / 2 - prplBet X α n t ω ^ 3 / 3) * d t := by
    rw [hquad_sum]; dsimp only [L] at hpsi_split ⊢; linarith
  rw [secondOrderStat_def, prplWidth_def,
    show ∑ t ∈ Finset.range n, prplBet X α n t ω = Real.sqrt n * B by
      dsimp only [B]; field_simp [hsqrt_pos.ne'],
    show (n : ℝ) * (2 * (Real.log (2 / α) + 4 * ∑ t ∈ Finset.range n,
        psiE (prplBet X α n t ω) * d t) / (Real.sqrt n * B) - γ₁ / Real.sqrt n) =
        Real.sqrt n * (2 * (Real.log (2 / α) + 4 * ∑ t ∈ Finset.range n,
          psiE (prplBet X α n t ω) * d t) - γ₁ * B) / B by
      field_simp [hsqrt_pos.ne', hB_pos.ne']; rw [Real.sq_sqrt hn_pos.le], hA_eq]
  ring

private lemma prpl_cubic_and_quartic_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX01 : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1)
    (hvar : 0 < variance (X 0) P) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (1 / Real.sqrt n) * ∑ t ∈ Finset.range n, prplBet X α n t ω)
        atTop (𝓝 (Real.sqrt (2 * Real.log (2 / α) / variance (X 0) P))) ∧
      Tendsto (fun n : ℕ ↦
        (Real.sqrt n * (2 * ∑ t ∈ Finset.range n,
          (prplBet X α n t ω ^ 3 / 3) * (X t ω - sampleMeanPrefix X t ω) ^ 2)) /
          ((1 / Real.sqrt n) * ∑ t ∈ Finset.range n, prplBet X α n t ω) -
          4 * Real.log (2 / α) / 3) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦
        (Real.sqrt n * (2 * ∑ t ∈ Finset.range n,
          (4 * psiE (prplBet X α n t ω) - prplBet X α n t ω ^ 2 / 2 -
            prplBet X α n t ω ^ 3 / 3) * (X t ω - sampleMeanPrefix X t ω) ^ 2)) /
          ((1 / Real.sqrt n) * ∑ t ∈ Finset.range n, prplBet X α n t ω)) atTop (𝓝 0) := by
  set σ2 : ℝ := variance (X 0) P; set σ : ℝ := Real.sqrt σ2
  set L : ℝ := 2 * Real.log (2 / α); set b : ℝ := Real.sqrt (L / σ2)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar
  have hL_pos : 0 < L := mul_pos two_pos (Real.log_pos ((one_lt_div hα0).mpr (by linarith)))
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (div_pos hL_pos hvar)
  have hL2 : MemLp (X 0) 2 P := MemLp.of_bound (hX 0).aestronglyMeasurable 1
    ((hX01 0).mono fun ω hω ↦ by rw [Real.norm_of_nonneg hω.1]; exact hω.2)
  filter_upwards [predVar_tendsto_variance_ae hX hindep hident hL2,
    prplBet_sum_tendsto_ae hX hindep hident hL2 hvar hα0 hα1, ae_all_iff.mpr hX01] with ω hV hB h01
  have hd1 : ∀ t, (X t ω - sampleMeanPrefix X t ω) ^ 2 ≤ 1 := fun t ↦ by
    have hm := sampleMeanPrefix_mem_Icc h01 t
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _)
      (abs_le.mpr ⟨by linarith [(h01 t).1, hm.2], by linarith [(h01 t).2, hm.1]⟩)
  have hd : Tendsto (fun n : ℕ ↦ (∑ t ∈ Finset.range n, (X t ω - sampleMeanPrefix X t ω) ^ 2) / n)
      atTop (𝓝 σ2) := by
    have hsub : Tendsto (fun n : ℕ ↦ predVar X n ω - (1 / 4 : ℝ) / n) atTop (𝓝 σ2) := by
      simpa only [sub_zero] using hV.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    refine hsub.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    dsimp only; rw [predVar_def, ite_eq_right_iff.mpr (by omega), add_div, add_sub_cancel_left]
  refine ⟨hB, ?_, ?_⟩
  · have hV32 : Tendsto (fun t : ℕ ↦ (predVar X t ω * Real.sqrt (predVar X t ω))⁻¹ -
        (σ2 * σ)⁻¹) atTop (𝓝 0) := by
      have h1 := ((hV.mul (Real.continuous_sqrt.continuousAt.tendsto.comp hV)).inv₀
        (mul_pos hvar hσ_pos).ne').sub_const (σ2 * σ)⁻¹
      rwa [sub_self] at h1
    have hmean : Tendsto (fun n : ℕ ↦ (∑ t ∈ Finset.range n,
        (X t ω - sampleMeanPrefix X t ω) ^ 2 / (predVar X t ω * Real.sqrt (predVar X t ω))) / n)
        atTop (𝓝 (1 / σ)) := by
      have hdm : Tendsto (fun n : ℕ ↦
          ((∑ t ∈ Finset.range n, (X t ω - sampleMeanPrefix X t ω) ^ 2) / n) * (σ2 * σ)⁻¹)
          atTop (𝓝 (1 / σ)) := by
        have h1 := hd.mul_const (σ2 * σ)⁻¹
        rwa [show σ2 * (σ2 * σ)⁻¹ = 1 / σ by field_simp [hvar.ne', hσ_pos.ne']] at h1
      have hadd := (weighted_cesaro_bdd_zero (fun _ ↦ sq_nonneg _) hd1 hV32).add hdm
      rw [zero_add] at hadd
      refine hadd.congr fun n ↦ ?_
      rw [div_mul_eq_mul_div, ← add_div, Finset.sum_mul, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [div_eq_mul_inv]; ring
    have hnum : Tendsto (fun n : ℕ ↦ Real.sqrt n * (2 * ∑ t ∈ Finset.range n,
        (prplBet X α n t ω ^ 3 / 3) * (X t ω - sampleMeanPrefix X t ω) ^ 2))
        atTop (𝓝 ((2 / 3 * (L * Real.sqrt L)) * (1 / σ))) := by
      refine (hmean.const_mul (2 / 3 * (L * Real.sqrt L))).congr'
        (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
      dsimp only
      rw [mul_div_assoc', Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hV_pos := predVar_pos X t ω
      have hV_sqrt_pos : 0 < Real.sqrt (predVar X t ω) := Real.sqrt_pos.mpr hV_pos
      rw [show prplBet X α n t ω ^ 3 = (L * Real.sqrt L) /
          ((n * Real.sqrt n) * (predVar X t ω * Real.sqrt (predVar X t ω))) by
        rw [prplBet_def, Real.sqrt_div hL_pos.le, Real.sqrt_mul hn_pos.le, div_pow, mul_pow,
          pow_succ, Real.sq_sqrt hL_pos.le, pow_succ, Real.sq_sqrt hn_pos.le,
          pow_succ, Real.sq_sqrt hV_pos.le]]
      field_simp [hn_pos.ne', hsqrt_pos.ne', hV_pos.ne', hV_sqrt_pos.ne']
    have hq := (hnum.div hB hb_pos.ne').sub_const (4 * Real.log (2 / α) / 3)
    have hlim_eq : 2 / 3 * (L * Real.sqrt L) * (1 / σ) / b - 4 * Real.log (2 / α) / 3 = 0 := by
      rw [show b = Real.sqrt L / σ by dsimp only [b, σ]; rw [Real.sqrt_div hL_pos.le],
        show 2 / 3 * (L * Real.sqrt L) * (1 / σ) / (Real.sqrt L / σ) = 2 * L / 3 by
          field_simp [hσ_pos.ne', (Real.sqrt_pos.mpr hL_pos).ne']]
      dsimp only [L]; ring
    rwa [hlim_eq] at hq
  · obtain ⟨δ, hδ_pos, hδ_le, hle_ev⟩ := det_eventually_bet_le (fun t ↦ predVar_pos X t ω) hV
      hvar hL_pos (by norm_num : (0 : ℝ) < 1 / 2)
    have htop : Tendsto (fun n : ℕ ↦ ((L / δ) ^ 2 / Real.sqrt n) *
        ((∑ t ∈ Finset.range n, (X t ω - sampleMeanPrefix X t ω) ^ 2) / n)) atTop (𝓝 0) := by
      simpa only [zero_mul] using (tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) :
          Tendsto (fun n : ℕ ↦ (L / δ) ^ 2 / Real.sqrt n) atTop (𝓝 0)).mul hd
    have hnum_zero : Tendsto (fun n : ℕ ↦ Real.sqrt n * (2 * ∑ t ∈ Finset.range n,
        (4 * psiE (prplBet X α n t ω) - prplBet X α n t ω ^ 2 / 2 -
          prplBet X α n t ω ^ 3 / 3) * (X t ω - sampleMeanPrefix X t ω) ^ 2)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
      · filter_upwards [hle_ev] with n hn
        exact mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg zero_le_two (Finset.sum_nonneg fun t _ ↦
          mul_nonneg (four_mul_psiE_cubic_bounds (c := 1 / 2) (prplBet_nonneg X α n t ω)
            (by rw [prplBet_def]; exact hn t) (by norm_num)).1 (sq_nonneg _)))
      · filter_upwards [hle_ev, eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩] with n hn hn1
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
        have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
        calc Real.sqrt n * (2 * ∑ t ∈ Finset.range n,
              (4 * psiE (prplBet X α n t ω) - prplBet X α n t ω ^ 2 / 2 -
                prplBet X α n t ω ^ 3 / 3) * (X t ω - sampleMeanPrefix X t ω) ^ 2)
            ≤ Real.sqrt n * (2 * ∑ t ∈ Finset.range n,
                ((L / δ) ^ 2 / (2 * (n : ℝ) ^ 2)) * (X t ω - sampleMeanPrefix X t ω) ^ 2) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
                zero_le_two) (Real.sqrt_nonneg _)
              have hb := (four_mul_psiE_cubic_bounds (c := 1 / 2) (prplBet_nonneg X α n t ω)
                (by rw [prplBet_def]; exact hn t) (by norm_num)).2
              have hV_pos := predVar_pos X t ω
              have h4 : prplBet X α n t ω ^ 4 ≤ (L / δ) ^ 2 / (n : ℝ) ^ 2 := by
                rw [show prplBet X α n t ω ^ 4 = (prplBet X α n t ω ^ 2) ^ 2 by ring,
                  prplBet_def, Real.sq_sqrt (div_nonneg hL_pos.le (mul_nonneg hn_pos.le hV_pos.le))]
                have hdiv : L / (n * predVar X t ω) ≤ (L / δ) / n := by
                  rw [div_div, mul_comm δ n]
                  exact div_le_div_of_nonneg_left hL_pos.le (mul_pos hn_pos hδ_pos)
                    (mul_le_mul_of_nonneg_left (hδ_le t) hn_pos.le)
                simpa [div_pow] using
                  pow_le_pow_left₀ (div_nonneg hL_pos.le (mul_nonneg hn_pos.le hV_pos.le)) hdiv 2
              exact hb.trans (by
                rw [show (4 : ℝ) * (1 - 1 / 2) = 2 by norm_num,
                  show (L / δ) ^ 2 / (2 * (n : ℝ) ^ 2) = ((L / δ) ^ 2 / (n : ℝ) ^ 2) / 2 by ring]
                exact div_le_div_of_nonneg_right h4 zero_le_two)
          _ = ((L / δ) ^ 2 / Real.sqrt n) *
                ((∑ t ∈ Finset.range n, (X t ω - sampleMeanPrefix X t ω) ^ 2) / n) := by
              rw [← Finset.mul_sum]; field_simp [hn_pos.ne', hsqrt_pos.ne']
              rw [Real.sq_sqrt hn_pos.le]
    have hdiv := hnum_zero.div hB hb_pos.ne'
    rwa [zero_div] at hdiv

private lemma prpl_quad_diff_prob_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX01 : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1)
    (hvar : 0 < variance (X 0) P) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ |(1 / Real.sqrt n) *
      ∑ t ∈ Finset.range n,
        (((X t ω - sampleMeanPrefix X t ω) ^ 2 - variance (X 0) P) / predVar X t ω +
          (Real.sqrt (variance (X 0) P) / Real.sqrt (predVar X t ω) - 1) ^ 2 -
          ((X t ω - ∫ x, X 0 x ∂P) ^ 2 - variance (X 0) P) / variance (X 0) P)|})
      atTop (𝓝 0) := by
  obtain ⟨hsub, hZ_bdd, hμhat_bdd, hY0, hZ0, hσ2_le⟩ := ae_bounds_of_Icc hX hident hX01
  set μ : ℝ := ∫ x, X 0 x ∂P; set σ2 : ℝ := variance (X 0) P
  set σ : ℝ := Real.sqrt σ2; set δ₀ : ℝ := σ2 / 2
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar
  have hσ_sq : σ ^ 2 = σ2 := Real.sq_sqrt hvar.le
  have hδ₀_pos : 0 < δ₀ := half_pos hvar
  have hL2 : MemLp (X 0) 2 P := MemLp.of_bound (hX 0).aestronglyMeasurable 1
    ((hX01 0).mono fun ω hω ↦ by rw [Real.norm_of_nonneg hω.1]; exact hω.2)
  have hV_ae := predVar_tendsto_variance_ae hX hindep hident hL2
  have hμhat_m : ∀ k, Measurable (sampleMeanPrefix X k) := fun k ↦
    (stronglyMeasurable_sampleMeanPrefix hX k).measurable.mono ((prefixFiltration X hX).le k) le_rfl
  have hV_m : ∀ k, Measurable (predVar X k) := fun k ↦
    (stronglyMeasurable_predVar hX k).measurable.mono ((prefixFiltration X hX).le k) le_rfl
  let W : ℕ → Ω → ℝ := fun t ω ↦ max δ₀ (predVar X t ω)
  have hW_ge : ∀ t ω, δ₀ ≤ W t ω := fun _ _ ↦ le_max_left _ _
  have hW_pos : ∀ t ω, 0 < W t ω := fun t ω ↦ hδ₀_pos.trans_le (hW_ge t ω)
  have hW_sub : ∀ t ω, |W t ω - σ2| ≤ |predVar X t ω - σ2| := fun t ω ↦ by
    dsimp only [W]; rcases le_total δ₀ (predVar X t ω) with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h, abs_of_neg (by dsimp [δ₀]; linarith),
        abs_of_neg (by dsimp [δ₀] at h; linarith)]; linarith
  have hW_m_filt : ∀ t, Measurable[prefixFiltration X hX t] (W t) := fun t ↦
    measurable_const.max (stronglyMeasurable_predVar hX t).measurable
  have hW_m : ∀ t, Measurable (W t) := fun t ↦
    (hW_m_filt t).mono ((prefixFiltration X hX).le t) le_rfl
  have hW_sq_int : ∀ t, Integrable (fun ω ↦ (W t ω - σ2) ^ 2) P := fun t ↦
    integrable_sq_of_ae_abs_le ((hW_m t).sub_const σ2)
      ((ae_abs_predVar_sub_le_two hX hident hX01 t).mono fun ω h ↦ (hW_sub t ω).trans h)
  have hW_sq_sum : ∀ (n : ℕ), 1 ≤ n →
      ∑ t ∈ Finset.range n, ∫ ω, (W t ω - σ2) ^ 2 ∂P ≤ 1 + 32 * (1 + Real.log n) ^ 2 := by
    intro n hn
    rw [← Finset.sum_range_add_sum_Ico _ hn, Finset.range_one, Finset.sum_singleton]
    have h0 : ∫ ω, (W 0 ω - σ2) ^ 2 ∂P ≤ 1 := by
      rw [show (fun ω ↦ (W 0 ω - σ2) ^ 2) = fun _ ↦ (max δ₀ (1 / 4) - σ2) ^ 2 from
        funext fun ω ↦ by simp [W], integral_const, probReal_univ, one_smul]
      have hge0 : (0 : ℝ) ≤ max δ₀ (1 / 4) :=
        (by norm_num : (0 : ℝ) ≤ 1 / 4).trans (le_max_right _ _)
      have hle1 : max δ₀ (1 / 4 : ℝ) ≤ 1 := max_le (by dsimp [δ₀]; linarith) (by norm_num)
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)
    have htail : ∑ t ∈ Finset.Ico 1 n, ∫ ω, (W t ω - σ2) ^ 2 ∂P ≤ 32 * (1 + Real.log n) ^ 2 := by
      have hterm : ∀ t ∈ Finset.Ico 1 n,
          ∫ ω, (W t ω - σ2) ^ 2 ∂P ≤ 32 * (1 + Real.log n) * ((1 : ℝ) / t) := fun t ht ↦ by
        have ht1 : 1 ≤ t := (Finset.mem_Ico.mp ht).1
        have hle1 : ∫ ω, (W t ω - σ2) ^ 2 ∂P ≤ ∫ ω, (predVar X t ω - σ2) ^ 2 ∂P :=
          integral_mono (hW_sq_int t) (integrable_sq_of_ae_abs_le ((hV_m t).sub_const σ2)
            (ae_abs_predVar_sub_le_two hX hident hX01 t)) fun ω ↦ by
              rw [← sq_abs (W t ω - σ2), ← sq_abs (predVar X t ω - σ2)]
              exact pow_le_pow_left₀ (abs_nonneg _) (hW_sub t ω) 2
        have hlog_le := Real.log_le_log (Nat.cast_pos.mpr ht1)
          (Nat.cast_le.mpr (Finset.mem_Ico.mp ht).2.le)
        exact ((hle1.trans (integral_sq_predVar_sub_variance hX hindep hident hX01 ht1)).trans
          (div_le_div_of_nonneg_right
            (by linarith : 32 * (1 + Real.log t) ≤ 32 * (1 + Real.log n))
            (Nat.cast_nonneg t))).trans_eq (by ring)
      have hharm : ∑ t ∈ Finset.Ico 1 n, (1 : ℝ) / t ≤ 1 + Real.log n :=
        (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Ico_subset_Ico le_rfl (Nat.le_succ n)) fun _ _ _ ↦ by positivity).trans
          (harmonic_sum_le hn)
      have hlog_nn : 0 ≤ 1 + Real.log n := by linarith [Real.log_nonneg (Nat.one_le_cast.mpr hn)]
      exact (((Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum ..).symm).trans
        (mul_le_mul_of_nonneg_left hharm (by positivity))).trans_eq (by ring)
    linarith
  have hlim_log2 : Tendsto (fun n : ℕ ↦ (1 + 32 * (1 + Real.log n) ^ 2) / Real.sqrt n)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.sqrt n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun n : ℕ ↦ 32 * ((1 + Real.log n) ^ 2 / Real.sqrt n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_one_add_log_sq_div_sqrt.const_mul 32
    have h12 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.sqrt n +
        32 * ((1 + Real.log n) ^ 2 / Real.sqrt n)) atTop (𝓝 0) := by
      simpa only [add_zero] using h1.add h2
    exact h12.congr fun n ↦ by ring
  have hlim_log1 : Tendsto (fun n : ℕ ↦ (2 + Real.log n) / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_log2
      (eventually_atTop.mpr ⟨1, fun n hn ↦
        div_nonneg (by linarith [Real.log_nonneg (Nat.one_le_cast.mpr hn)]) (Real.sqrt_nonneg _)⟩)
      (eventually_atTop.mpr ⟨1, fun n hn ↦ by
        have hl := Real.log_nonneg (Nat.one_le_cast.mpr hn)
        exact div_le_div_of_nonneg_right (by nlinarith) (Real.sqrt_nonneg _)⟩)
  let termOf : (ℕ → Ω → ℝ) → ℕ → Ω → ℝ := fun F t ω ↦
    ((X t ω - sampleMeanPrefix X t ω) ^ 2 - σ2) / F t ω +
      (σ / Real.sqrt (F t ω) - 1) ^ 2 - ((X t ω - μ) ^ 2 - σ2) / σ2
  have htermOf_m : ∀ {F : ℕ → Ω → ℝ}, (∀ t, Measurable (F t)) → ∀ t, Measurable (termOf F t) :=
    fun hF t ↦ (((((hX t).sub (hμhat_m t)).pow_const 2).sub_const σ2).div (hF t)).add
      (((measurable_const.div (hF t).sqrt).sub_const 1).pow_const 2) |>.sub
      (((((hX t).sub_const μ).pow_const 2).sub_const σ2).div_const σ2)
  have hdiff_prob := prob_zero_of_ae (f := fun n ω ↦ (1 / Real.sqrt n) *
      ∑ t ∈ Finset.range n, (termOf (predVar X) t ω - termOf W t ω))
    (fun n ↦ (measurable_const.mul (Finset.measurable_sum _ fun t _ ↦
      (htermOf_m hV_m t).sub (htermOf_m hW_m t))).aestronglyMeasurable) (by
      filter_upwards [hV_ae] with ω hω
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hω (σ2 / 2) hδ₀_pos
      have hconst : Tendsto (fun n : ℕ ↦ (1 / Real.sqrt n) *
          ∑ t ∈ Finset.range N, (termOf (predVar X) t ω - termOf W t ω)) atTop (𝓝 0) := by
        simpa only [zero_mul] using (tendsto_const_nhds.div_atTop
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) :
            Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.sqrt n) atTop (𝓝 0)).mul_const _
      refine hconst.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
      have htail : ∑ t ∈ Finset.Ico N n, (termOf (predVar X) t ω - termOf W t ω) = 0 :=
        Finset.sum_eq_zero fun t ht ↦ by
          have hlt := hN t (Finset.mem_Ico.mp ht).1
          rw [Real.dist_eq, abs_sub_lt_iff] at hlt
          dsimp only [termOf, W]; rw [max_eq_right (by dsimp [δ₀]; linarith), sub_self]
      dsimp only; congr 1; rw [← Finset.sum_range_add_sum_Ico _ hn, htail, add_zero])
  have h1W_bdd : ∀ t, ∀ᵐ ω ∂P, |1 / W t ω - 1 / σ2| ≤ 3 / σ2 := fun t ↦
    Eventually.of_forall fun ω ↦ by
      have h1 : 0 ≤ 1 / W t ω := by positivity
      have h2 : 1 / W t ω ≤ 2 / σ2 :=
        (div_le_div_of_nonneg_left zero_le_one hδ₀_pos (hW_ge t ω)).trans_eq
          (by dsimp [δ₀]; field_simp [hvar.ne'])
      have hinv : 0 < 1 / σ2 := by positivity
      exact abs_le.mpr ⟨by linarith [show 3 / σ2 = 3 * (1 / σ2) by ring],
        by linarith [show 2 / σ2 = 2 * (1 / σ2) by ring, show 3 / σ2 = 3 * (1 / σ2) by ring]⟩
  have hI1_prob := prob_zero_martingale_avg hX hindep (fun x ↦ (x - μ) ^ 2 - σ2)
    (((measurable_id.sub_const μ).pow_const 2).sub_const σ2) hZ_bdd hZ0
    (fun k ω ↦ 1 / W k ω - 1 / σ2) (fun k ↦ (measurable_const.div (hW_m_filt k)).sub_const _)
    (C := 3 / σ2) (by positivity) h1W_bdd
    (b := fun n ↦ (4 / σ2 ^ 4) * ((1 + 32 * (1 + Real.log n) ^ 2) / Real.sqrt n))
    (by simpa only [mul_zero] using hlim_log2.const_mul (4 / σ2 ^ 4)) fun n hn ↦ by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hsqrt_le : Real.sqrt n ≤ n := Real.sqrt_le_iff.mpr
        ⟨hn_pos.le, by have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; nlinarith⟩
      have hterm : ∀ t ∈ Finset.range n,
          ∫ ω, (1 / W t ω - 1 / σ2) ^ 2 ∂P ≤ (4 / σ2 ^ 4) * ∫ ω, (W t ω - σ2) ^ 2 ∂P :=
        fun t _ ↦ by
          rw [← integral_const_mul]
          refine integral_mono (integrable_sq_of_ae_abs_le
            ((measurable_const.div (hW_m t)).sub_const _) (h1W_bdd t))
            ((hW_sq_int t).const_mul _) fun ω ↦ ?_
          have hden : σ2 ^ 2 / 2 ≤ W t ω * σ2 := by
            have := hW_ge t ω; dsimp [δ₀] at this; nlinarith
          rw [show 1 / W t ω - 1 / σ2 = -(W t ω - σ2) / (W t ω * σ2) by
            field_simp [(hW_pos t ω).ne', hvar.ne']; ring, div_pow, neg_sq]
          exact (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
            (pow_le_pow_left₀ (by positivity) hden 2)).trans_eq (by field_simp [hvar.ne']; ring)
      have hsum := ((Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum ..).symm).trans
        (mul_le_mul_of_nonneg_left (hW_sq_sum n hn) (by positivity))
      exact ((mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (n : ℝ))).trans_eq
        (by ring)).trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
          (Real.sqrt_pos.mpr hn_pos) hsqrt_le) (by positivity))
  have h2W_bdd : ∀ t, ∀ᵐ ω ∂P, |2 * (μ - sampleMeanPrefix X t ω) / W t ω| ≤ 4 / σ2 := fun t ↦
    (hμhat_bdd t).mono fun ω hω ↦ by
      rw [abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos (hW_pos t ω)]
      exact (div_le_div₀ zero_le_two (by linarith) hδ₀_pos (hW_ge t ω)).trans_eq
        (by dsimp [δ₀]; field_simp [hvar.ne']; ring)
  have hI2_prob := prob_zero_martingale_avg hX hindep (fun x ↦ x - μ) (measurable_id.sub_const μ)
    hsub hY0 (fun k ω ↦ 2 * (μ - sampleMeanPrefix X k ω) / W k ω)
    (fun k ↦ (measurable_const.mul
      (measurable_const.sub (stronglyMeasurable_sampleMeanPrefix hX k).measurable)).div
      (hW_m_filt k)) (C := 4 / σ2) (by positivity) h2W_bdd
    (b := fun n ↦ (16 / σ2 ^ 2) * ((2 + Real.log n) / Real.sqrt n))
    (by simpa only [mul_zero] using hlim_log1.const_mul (16 / σ2 ^ 2)) fun n hn ↦ by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hsqrt_le : Real.sqrt n ≤ n := Real.sqrt_le_iff.mpr
        ⟨hn_pos.le, by have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; nlinarith⟩
      have hterm : ∀ t ∈ Finset.range n,
          ∫ ω, (2 * (μ - sampleMeanPrefix X t ω) / W t ω) ^ 2 ∂P ≤
            (16 / σ2 ^ 2) * ∫ ω, (μ - sampleMeanPrefix X t ω) ^ 2 ∂P := fun t _ ↦ by
        rw [← integral_const_mul]
        refine integral_mono (integrable_sq_of_ae_abs_le ((measurable_const.mul
          (measurable_const.sub (hμhat_m t))).div (hW_m t)) (h2W_bdd t))
          ((integrable_sq_of_ae_abs_le (measurable_const.sub (hμhat_m t)) (hμhat_bdd t)).const_mul
            _) fun ω ↦ by
            rw [div_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
            exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
              (pow_le_pow_left₀ hδ₀_pos.le (hW_ge t ω) 2)).trans_eq
              (by dsimp [δ₀]; field_simp [hvar.ne']; ring)
      have hsum := ((Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum ..).symm).trans
        (mul_le_mul_of_nonneg_left
          (sum_integral_sq_sub_sampleMeanPrefix_le hX hindep hident hX01 hn) (by positivity))
      exact ((mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (n : ℝ))).trans_eq
        (by ring)).trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
          (by linarith [Real.log_nonneg (Nat.one_le_cast.mpr hn)])
          (Real.sqrt_pos.mpr hn_pos) hsqrt_le) (by positivity))
  have h3W_int : ∀ t, Integrable (fun ω ↦ (μ - sampleMeanPrefix X t ω) ^ 2 / W t ω) P := fun t ↦
    integrable_of_ae_abs_le (((measurable_const.sub (hμhat_m t)).pow_const 2).div (hW_m t))
      (C := 2 / σ2) ((hμhat_bdd t).mono fun ω hω ↦ by
        rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (hW_pos t ω).le)]
        have hsq1 : (μ - sampleMeanPrefix X t ω) ^ 2 ≤ 1 := by
          rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hω
        exact (div_le_div₀ zero_le_one hsq1 hδ₀_pos (hW_ge t ω)).trans_eq
          (by dsimp [δ₀]; field_simp [hvar.ne']))
  have hI3_prob := prob_zero_nonneg_avg (f := fun t ω ↦ (μ - sampleMeanPrefix X t ω) ^ 2 / W t ω)
    (fun t ω ↦ div_nonneg (sq_nonneg _) (hW_pos t ω).le) h3W_int
    (b := fun n ↦ (2 / σ2) * ((2 + Real.log n) / Real.sqrt n))
    (by simpa only [mul_zero] using hlim_log1.const_mul (2 / σ2)) fun n hn ↦ by
      have hterm : ∀ t ∈ Finset.range n,
          ∫ ω, (μ - sampleMeanPrefix X t ω) ^ 2 / W t ω ∂P ≤
            (2 / σ2) * ∫ ω, (μ - sampleMeanPrefix X t ω) ^ 2 ∂P := fun t _ ↦ by
        rw [← integral_const_mul]
        exact integral_mono (h3W_int t)
          ((integrable_sq_of_ae_abs_le (measurable_const.sub (hμhat_m t)) (hμhat_bdd t)).const_mul
            _) fun ω ↦ (div_le_div_of_nonneg_left (sq_nonneg _) hδ₀_pos (hW_ge t ω)).trans_eq
            (by dsimp [δ₀]; field_simp [hvar.ne'])
      have hsum := ((Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum ..).symm).trans
        (mul_le_mul_of_nonneg_left
          (sum_integral_sq_sub_sampleMeanPrefix_le hX hindep hident hX01 hn) (by positivity))
      exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)
  have hpt4 : ∀ t ω, (σ / Real.sqrt (W t ω) - 1) ^ 2 ≤ (4 / σ2 ^ 2) * (W t ω - σ2) ^ 2 := by
    intro t ω
    have hW_p := hW_pos t ω; have hWs_p : 0 < Real.sqrt (W t ω) := Real.sqrt_pos.mpr hW_p
    have hden : δ₀ ≤ Real.sqrt (W t ω) * (σ + Real.sqrt (W t ω)) :=
      (hW_ge t ω).trans (by nlinarith [Real.sq_sqrt hW_p.le, mul_pos hWs_p hσ_pos])
    rw [show σ / Real.sqrt (W t ω) - 1 =
        -(W t ω - σ2) / (Real.sqrt (W t ω) * (σ + Real.sqrt (W t ω))) by
        field_simp [hWs_p.ne', (add_pos hσ_pos hWs_p).ne']
        ring_nf; rw [Real.sq_sqrt hW_p.le, hσ_sq]; ring, div_pow, neg_sq]
    exact (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (pow_le_pow_left₀ hδ₀_pos.le hden 2)).trans_eq (by dsimp [δ₀]; field_simp [hvar.ne']; ring)
  have hterm4_int : ∀ t, Integrable (fun ω ↦ (σ / Real.sqrt (W t ω) - 1) ^ 2) P := fun t ↦
    ((hW_sq_int t).const_mul (4 / σ2 ^ 2)).mono'
      (((measurable_const.div (hW_m t).sqrt).sub_const 1).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt4 t ω)
  have hI4_prob := prob_zero_nonneg_avg (f := fun t ω ↦ (σ / Real.sqrt (W t ω) - 1) ^ 2)
    (fun _ _ ↦ sq_nonneg _) hterm4_int
    (b := fun n ↦ (4 / σ2 ^ 2) * ((1 + 32 * (1 + Real.log n) ^ 2) / Real.sqrt n))
    (by simpa only [mul_zero] using hlim_log2.const_mul (4 / σ2 ^ 2)) fun n hn ↦ by
      have hsum : ∑ t ∈ Finset.range n, ∫ ω, (σ / Real.sqrt (W t ω) - 1) ^ 2 ∂P ≤
          (4 / σ2 ^ 2) * (1 + 32 * (1 + Real.log n) ^ 2) :=
        ((Finset.sum_le_sum fun t _ ↦
          (integral_mono (hterm4_int t) ((hW_sq_int t).const_mul _) (hpt4 t)).trans_eq
            (integral_const_mul _ _)).trans_eq (Finset.mul_sum ..).symm).trans
          (mul_le_mul_of_nonneg_left (hW_sq_sum n hn) (by positivity))
      exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)
  have htrunc_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      |(1 / Real.sqrt n) * ∑ t ∈ Finset.range n, termOf W t ω|}) atTop (𝓝 0) := fun ε hε ↦ by
    refine (prob_zero_add (prob_zero_add hI1_prob hI2_prob)
      (prob_zero_add hI3_prob hI4_prob) ε hε).congr fun n ↦ ?_
    congr 2; ext ω
    rw [show (1 / Real.sqrt n) * ∑ t ∈ Finset.range n, termOf W t ω =
        ((1 / Real.sqrt n) * ∑ t ∈ Finset.range n, ((X t ω - μ) ^ 2 - σ2) * (1 / W t ω - 1 / σ2) +
          (1 / Real.sqrt n) * ∑ t ∈ Finset.range n,
            (X t ω - μ) * (2 * (μ - sampleMeanPrefix X t ω) / W t ω)) +
        ((1 / Real.sqrt n) * ∑ t ∈ Finset.range n, (μ - sampleMeanPrefix X t ω) ^ 2 / W t ω +
          (1 / Real.sqrt n) * ∑ t ∈ Finset.range n, (σ / Real.sqrt (W t ω) - 1) ^ 2) by
      dsimp only [termOf]
      rw [← mul_add, ← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun t _ ↦ by
        field_simp [(hW_pos t ω).ne', hvar.ne']; ring]
  intro ε hε
  refine (prob_zero_add hdiff_prob htrunc_prob ε hε).congr fun n ↦ ?_
  congr 2; ext ω
  rw [show (1 / Real.sqrt n) * ∑ t ∈ Finset.range n, (termOf (predVar X) t ω - termOf W t ω) +
      (1 / Real.sqrt n) * ∑ t ∈ Finset.range n, termOf W t ω =
      (1 / Real.sqrt n) * ∑ t ∈ Finset.range n, termOf (predVar X) t ω by
    rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ sub_add_cancel _ _]

/-! ### 6. Main theorems: Proposition `prop:second-order-mpeb` (Part 2, PrPl-EB) -/

/-- **Proposition `prop:second-order-mpeb` (Part 2, PrPl-EB with untruncated `prplBet`)**:
for i.i.d. `[0, 1]`-valued observations with positive variance `σ² = Var(X₀) > 0` and
`α ∈ (0, 1]`, the second-order width statistic satisfies
`secondOrderStat (prplWidth X (prplBet X α ·) α) γ₁ n ω = 4 log(2/α) / 3 + T_n ω + R_n ω`,
where `T_n = prplSecondOrderT` is measurable, integrable, and zero-mean, and
`R_n = prplSecondOrderRem` is measurable and converges to `0` in probability. -/
theorem prop_second_order_prpl {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX01 : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1)
    (hvar : 0 < variance (X 0) P) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    let μ : ℝ := ∫ x, X 0 x ∂P
    let σ : ℝ := Real.sqrt (variance (X 0) P)
    let γ₁ : ℝ := 2 * σ * Real.sqrt (2 * Real.log (2 / α))
    let T : ℕ → Ω → ℝ := prplSecondOrderT X μ σ α
    let R : ℕ → Ω → ℝ := prplSecondOrderRem X (prplBet X α) μ σ α
    (∀ n, Measurable (T n)) ∧
    (∀ n, Measurable (R n)) ∧
    (∀ n ≥ 1, ∀ ω,
      secondOrderStat (fun k ω' ↦ prplWidth X (prplBet X α k) α k ω') γ₁ n ω =
        4 * Real.log (2 / α) / 3 + T n ω + R n ω) ∧
    (∀ n, Integrable (T n) P ∧ ∫ ω, T n ω ∂P = 0) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |R n ω|}) atTop (𝓝 0)) := by
  dsimp only
  set μ : ℝ := ∫ x, X 0 x ∂P; set σ2 : ℝ := variance (X 0) P; set σ : ℝ := Real.sqrt σ2
  set L : ℝ := 2 * Real.log (2 / α); set b : ℝ := Real.sqrt (L / σ2)
  set T : ℕ → Ω → ℝ := prplSecondOrderT X μ σ α
  set R : ℕ → Ω → ℝ := prplSecondOrderRem X (prplBet X α) μ σ α
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar
  have hσ_sq : σ ^ 2 = σ2 := Real.sq_sqrt hvar.le
  have hL_pos : 0 < L := mul_pos two_pos (Real.log_pos ((one_lt_div hα0).mpr (by linarith)))
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (div_pos hL_pos hvar)
  have hbet_m : ∀ k t, Measurable (prplBet X α k t) := fun k t ↦
    (stronglyMeasurable_prplBet hX α k t).measurable.mono ((prefixFiltration X hX).le t) le_rfl
  have hμhat_m : ∀ t, Measurable (sampleMeanPrefix X t) := fun t ↦
    (stronglyMeasurable_sampleMeanPrefix hX t).measurable.mono ((prefixFiltration X hX).le t) le_rfl
  refine ⟨fun n ↦ measurable_prplSecondOrderT hX μ σ α n,
    fun n ↦ measurable_prplSecondOrderRem_of hX hbet_m μ σ α n,
    fun n _ ω ↦ by rw [show R n ω = prplSecondOrderRem X (prplBet X α) μ σ α n ω from rfl,
      prplSecondOrderRem_def]; ring,
    fun n ↦ ⟨integrable_prplSecondOrderT hX hX01 μ σ α n,
      integral_prplSecondOrderT_eq_zero hX hident hX01 α n⟩, ?_⟩
  let B : ℕ → Ω → ℝ := fun n ω ↦ (1 / Real.sqrt n) * ∑ t ∈ Finset.range n, prplBet X α n t ω
  let d : ℕ → Ω → ℝ := fun t ω ↦ (X t ω - sampleMeanPrefix X t ω) ^ 2
  let R₁ : ℕ → Ω → ℝ := fun n ω ↦
    (Real.sqrt n * (2 * ∑ t ∈ Finset.range n, (prplBet X α n t ω ^ 3 / 3) * d t ω)) / B n ω -
      4 * Real.log (2 / α) / 3
  let R₂ : ℕ → Ω → ℝ := fun n ω ↦
    (Real.sqrt n * (2 * ∑ t ∈ Finset.range n,
      (4 * psiE (prplBet X α n t ω) - prplBet X α n t ω ^ 2 / 2 -
        prplBet X α n t ω ^ 3 / 3) * d t ω)) / B n ω
  let Q_diff : ℕ → Ω → ℝ := fun n ω ↦ (1 / Real.sqrt n) * ∑ t ∈ Finset.range n,
    (((X t ω - sampleMeanPrefix X t ω) ^ 2 - σ2) / predVar X t ω +
      (σ / Real.sqrt (predVar X t ω) - 1) ^ 2 - ((X t ω - μ) ^ 2 - σ2) / σ2)
  have hB_m : ∀ n, Measurable (B n) := fun n ↦
    measurable_const.mul (Finset.measurable_sum _ fun t _ ↦ hbet_m n t)
  have hd_m : ∀ t, Measurable (d t) := fun t ↦ ((hX t).sub (hμhat_m t)).pow_const 2
  have hae := prpl_cubic_and_quartic_ae hX hindep hident hX01 hvar hα0 hα1
  have hR1_prob := prob_zero_of_ae (f := R₁) (fun n ↦
    (((measurable_const.mul (measurable_const.mul (Finset.measurable_sum _ fun t _ ↦
      (((hbet_m n t).pow_const 3).div_const 3).mul (hd_m t)))).div (hB_m n)).sub_const _
    ).aestronglyMeasurable) (hae.mono fun _ h ↦ h.2.1)
  have hR2_prob := prob_zero_of_ae (f := R₂) (fun n ↦
    ((measurable_const.mul (measurable_const.mul (Finset.measurable_sum _ fun t _ ↦
      ((((measurable_const.mul (measurable_psiE_comp (hbet_m n t))).sub
        (((hbet_m n t).pow_const 2).div_const 2)).sub
        (((hbet_m n t).pow_const 3).div_const 3)).mul (hd_m t))))).div (hB_m n)
    ).aestronglyMeasurable) (hae.mono fun _ h ↦ h.2.2)
  have hratio_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ b / B n ω) atTop (𝓝 1) :=
    hae.mono fun ω h ↦ by
      have h1 : Tendsto (fun n ↦ b / B n ω) atTop (𝓝 (b / b)) :=
        tendsto_const_nhds.div h.1 hb_pos.ne'
      rwa [div_self hb_pos.ne'] at h1
  have hR3_prob := prob_zero_mul_of_ae_tendsto
    (A := fun n ω ↦ (σ * Real.sqrt L) * (b / B n ω)) (V := Q_diff)
    (fun n ↦ (measurable_const.mul (measurable_const.div (hB_m n))).aestronglyMeasurable)
    (hratio_ae.mono fun _ h ↦ by simpa only [mul_one] using h.const_mul (σ * Real.sqrt L))
    (prpl_quad_diff_prob_zero hX hindep hident hX01 hvar)
  have hU4_prob := prob_zero_of_ae (f := fun n ω ↦ b / B n ω - 1)
    (fun n ↦ ((measurable_const.div (hB_m n)).sub_const 1).aestronglyMeasurable)
    (hratio_ae.mono fun _ h ↦ by simpa only [sub_self] using h.sub_const 1)
  have hT_l2 := fun n ↦ integral_sq_prplSecondOrderT_le hX hindep hident hX01 hvar hα0 hα1 n
  have hR4_prob := prob_zero_mul_of_l2_bdd (U := fun n ω ↦ b / B n ω - 1) (T := T)
    (div_nonneg hL_pos.le hvar.le) hU4_prob (fun n ↦ (hT_l2 n).1) (fun n ↦ (hT_l2 n).2)
  intro ε hε
  refine (prob_zero_add (prob_zero_add hR1_prob hR2_prob) (prob_zero_add hR3_prob hR4_prob) ε hε
    ).congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  congr 2; ext ω
  have ⟨hB_pos, hdec⟩ := prpl_exact_decomp (X := X) (σ := σ) hα0 hα1 hn ω
  rw [show R n ω = (R₁ n ω + R₂ n ω) +
      ((σ * Real.sqrt L) * (b / B n ω) * Q_diff n ω + (b / B n ω - 1) * T n ω) by
    rw [show R n ω = prplSecondOrderRem X (prplBet X α) μ σ α n ω from rfl,
      prplSecondOrderRem_def, hdec]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hb_eq : b = Real.sqrt L / σ := by dsimp only [b, σ]; rw [Real.sqrt_div hL_pos.le]
    have hQT : Real.sqrt n * ((L / n) * ∑ t ∈ Finset.range n,
        ((d t ω - σ ^ 2) / predVar X t ω + (σ / Real.sqrt (predVar X t ω) - 1) ^ 2)) / b -
        T n ω = (σ * Real.sqrt L) * Q_diff n ω := by
      dsimp only [Q_diff, T, d]; rw [prplSecondOrderT_def, hσ_sq, hb_eq]
      have hfactor : Real.sqrt n * (L / n) / (Real.sqrt L / σ) =
          σ * Real.sqrt L * (1 / Real.sqrt n) := by
        field_simp [hn_pos.ne', hsqrt_pos.ne', hσ_pos.ne', (Real.sqrt_pos.mpr hL_pos).ne']
        rw [Real.sq_sqrt hL_pos.le, Real.sq_sqrt hn_pos.le]
      have hT_rew : Real.sqrt L / (σ * Real.sqrt n) *
          ∑ t ∈ Finset.range n, ((X t ω - μ) ^ 2 - σ2) =
          σ * Real.sqrt L * ((1 / Real.sqrt n) *
            ∑ t ∈ Finset.range n, ((X t ω - μ) ^ 2 - σ2) / σ2) := by
        rw [← Finset.sum_div]; field_simp [hσ_pos.ne', hsqrt_pos.ne', hvar.ne']; rw [← hσ_sq]
      rw [← mul_assoc, mul_div_right_comm, hfactor, hT_rew, mul_assoc, ← mul_sub, ← mul_sub,
        ← Finset.sum_sub_distrib]
    dsimp only [R₁, R₂, B, d] at hB_pos hdec hQT ⊢
    rw [show (σ * Real.sqrt L) * (b / (1 / Real.sqrt n * ∑ t ∈ Finset.range n, prplBet X α n t ω))
          * Q_diff n ω =
        (b / (1 / Real.sqrt n * ∑ t ∈ Finset.range n, prplBet X α n t ω)) *
          ((σ * Real.sqrt L) * Q_diff n ω) by ring, ← hQT]
    field_simp [hB_pos.ne', hb_pos.ne']; ring]

/-- **Proposition `prop:second-order-mpeb` (Part 2, PrPl-EB with truncated `prplBetTrunc`)**:
the same second-order expansion holds for `prplBetTrunc X c α` (`c ∈ (0, 1)`), since
`prplBetTrunc` coincides with `prplBet` eventually almost surely. -/
theorem prop_second_order_prpl_trunc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX01 : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1)
    (hvar : 0 < variance (X 0) P)
    {c α : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    let μ : ℝ := ∫ x, X 0 x ∂P
    let σ : ℝ := Real.sqrt (variance (X 0) P)
    let γ₁ : ℝ := 2 * σ * Real.sqrt (2 * Real.log (2 / α))
    let T : ℕ → Ω → ℝ := prplSecondOrderT X μ σ α
    let R : ℕ → Ω → ℝ := prplSecondOrderRem X (prplBetTrunc X c α) μ σ α
    (∀ n, Measurable (T n)) ∧
    (∀ n, Measurable (R n)) ∧
    (∀ n ≥ 1, ∀ ω,
      secondOrderStat (fun k ω' ↦ prplWidth X (prplBetTrunc X c α k) α k ω') γ₁ n ω =
        4 * Real.log (2 / α) / 3 + T n ω + R n ω) ∧
    (∀ n, Integrable (T n) P ∧ ∫ ω, T n ω ∂P = 0) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |R n ω|}) atTop (𝓝 0)) := by
  dsimp only
  set μ : ℝ := ∫ x, X 0 x ∂P; set σ : ℝ := Real.sqrt (variance (X 0) P)
  set R : ℕ → Ω → ℝ := prplSecondOrderRem X (prplBetTrunc X c α) μ σ α
  have hmain := prop_second_order_prpl hX hindep hident hX01 hvar hα0 hα1
  have hbetT_m : ∀ k t, Measurable (prplBetTrunc X c α k t) := fun k t ↦
    (stronglyMeasurable_prplBetTrunc hX c α k t).measurable.mono
      ((prefixFiltration X hX).le t) le_rfl
  have hR_m : ∀ n, Measurable (R n) := fun n ↦ measurable_prplSecondOrderRem_of hX hbetT_m μ σ α n
  refine ⟨hmain.1, hR_m,
    fun n _ ω ↦ by rw [show R n ω = prplSecondOrderRem X (prplBetTrunc X c α) μ σ α n ω from rfl,
      prplSecondOrderRem_def]; ring,
    hmain.2.2.2.1, ?_⟩
  have hL2 : MemLp (X 0) 2 P := MemLp.of_bound (hX 0).aestronglyMeasurable 1
    ((hX01 0).mono fun ω hω ↦ by rw [Real.norm_of_nonneg hω.1]; exact hω.2)
  have hL_pos : 0 < 2 * Real.log (2 / α) :=
    mul_pos two_pos (Real.log_pos ((one_lt_div hα0).mpr (by linarith)))
  have hdiff_prob := prob_zero_of_ae
    (f := fun n ω ↦ R n ω - prplSecondOrderRem X (prplBet X α) μ σ α n ω)
    (fun n ↦ ((hR_m n).sub (hmain.2.1 n)).aestronglyMeasurable) (by
      filter_upwards [predVar_tendsto_variance_ae hX hindep hident hL2] with ω hV
      obtain ⟨_, _, _, hle⟩ :=
        det_eventually_bet_le (fun t ↦ predVar_pos X t ω) hV hvar hL_pos hc0
      refine tendsto_const_nhds.congr' (hle.mono fun n hn ↦ ?_)
      dsimp only
      have heq_pt : ∀ t, prplBetTrunc X c α n t ω = prplBet X α n t ω := fun t ↦ by
        rw [prplBetTrunc_def, prplBet_def, min_eq_right (hn t)]
      have hw_eq : prplWidth X (prplBetTrunc X c α n) α n ω =
          prplWidth X (prplBet X α n) α n ω := by
        rw [prplWidth_def, prplWidth_def]; congr 1
        · congr 1; congr 1; congr 1; exact Finset.sum_congr rfl fun t _ ↦ by rw [heq_pt t]
        · exact Finset.sum_congr rfl fun t _ ↦ heq_pt t
      rw [show R n ω = prplSecondOrderRem X (prplBetTrunc X c α) μ σ α n ω from rfl,
        prplSecondOrderRem_def, prplSecondOrderRem_def, secondOrderStat_def, secondOrderStat_def,
        hw_eq, sub_self])
  intro ε hε
  refine (prob_zero_add hdiff_prob hmain.2.2.2.2 ε hε).congr fun n ↦ ?_
  congr 2; ext ω; rw [sub_add_cancel]

/-- **Proposition `prop:second-order-mpeb` (Part 2, `ciWidth` of `prplCI` with `prplBetTrunc`)**:
since `ciWidth (prplCI ...) = prplWidth ...`, the same second-order expansion holds directly for
the set width `ciWidth (prplCI X (prplBetTrunc X c α ·) α ·)`. -/
theorem prop_second_order_prplCI_trunc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX01 : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1)
    (hvar : 0 < variance (X 0) P)
    {c α : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    let μ : ℝ := ∫ x, X 0 x ∂P
    let σ : ℝ := Real.sqrt (variance (X 0) P)
    let γ₁ : ℝ := 2 * σ * Real.sqrt (2 * Real.log (2 / α))
    let T : ℕ → Ω → ℝ := prplSecondOrderT X μ σ α
    let R : ℕ → Ω → ℝ := prplSecondOrderRem X (prplBetTrunc X c α) μ σ α
    (∀ n, Measurable (T n)) ∧
    (∀ n, Measurable (R n)) ∧
    (∀ n ≥ 1, ∀ ω,
      secondOrderStat (fun k ω' ↦ ciWidth (prplCI X (prplBetTrunc X c α k) α k ω')) γ₁ n ω =
        4 * Real.log (2 / α) / 3 + T n ω + R n ω) ∧
    (∀ n, Integrable (T n) P ∧ ∫ ω, T n ω ∂P = 0) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |R n ω|}) atTop (𝓝 0)) := by
  have h := prop_second_order_prpl_trunc hX hindep hident hX01 hvar hc0 hc1 hα0 hα1
  refine ⟨h.1, h.2.1, fun n hn ω ↦ ?_, h.2.2.2.1, h.2.2.2.2⟩
  have hci : ciWidth (prplCI X (prplBetTrunc X c α n) α n ω) =
      prplWidth X (prplBetTrunc X c α n) α n ω :=
    ciWidth_prplCI X _ hα0 hα1 (fun _ _ ω' ↦ prplBetTrunc_nonneg X hc0.le α n _ ω')
      (fun _ _ ω' ↦ (prplBetTrunc_le X c α n _ ω').trans_lt hc1) ω
  simpa only [secondOrderStat_def, hci] using h.2.2.1 n hn ω

end Papers.arxiv_2310_01547
