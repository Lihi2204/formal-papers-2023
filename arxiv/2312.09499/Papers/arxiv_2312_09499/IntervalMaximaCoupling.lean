module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaoyu Li, Zhongquan Tan, "The limit
   theorems on extreme order statistics and partial sums of i.i.d. random variables",
   arXiv:2312.09499v1, https://arxiv.org/abs/2312.09499v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2312_09499.Defs
public import Papers.arxiv_2312_09499.WeakCoupling

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.CentralLimitTheorem
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Joint Asymptotic Independence of Disjoint Interval Maxima and Partial Sums (Lemma 2.8)

Joint probability limits for disjoint interval maxima `(M_n^X(a_r, b_r])_{r=1}^k` and normalized
partial sums `S_n / √n` (Lemma 2.8) from Li and Tan (`arXiv:2312.09499`), together with interval
index-count and threshold-product utilities.

## Main declarations

- `Papers.«arxiv-2312.09499».lemma_2_8_disjoint_interval_max_sum`: Lemma 2.8.
- `Papers.«arxiv-2312.09499».tendsto_probReal_forall_Iic_threshold`: product-threshold limit for
  subsets `J_n ⊆ {0, ..., n - 1}` of asymptotic density `L`.

## Source correspondence

- `main.tex` (`arXiv:2312.09499`, Section 2):
  - Lemma 2.8 (lines 285–293): `lemma_2_8_disjoint_interval_max_sum`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set Topology TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2312_09499

/-! ### 4. Joint Asymptotic Independence of Disjoint Interval Maxima and Partial Sums (Lemma 2.8) -/

/-- Exact index-set identification `{i < n | (i + 1) / n ∈ (u, v]} = Ico ⌊n u⌋₊ ⌊n v⌋₊` for
`0 ≤ u ≤ v ≤ 1` and `1 ≤ n`. -/
private lemma filter_range_Ioc_eq_Ico {n : ℕ} (hn : 1 ≤ n) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1)
    [DecidablePred fun i : ℕ ↦ (((i : ℝ) + 1) / (n : ℝ)) ∈ Set.Ioc u v] :
    (Finset.range n).filter (fun i : ℕ ↦ (((i : ℝ) + 1) / (n : ℝ)) ∈ Set.Ioc u v) =
      Finset.Ico ⌊(n : ℝ) * u⌋₊ ⌊(n : ℝ) * v⌋₊ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnu_nn : 0 ≤ (n : ℝ) * u := mul_nonneg hn_pos.le hu
  have hnv_nn : 0 ≤ (n : ℝ) * v := mul_nonneg hn_pos.le (hu.trans huv)
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, Set.mem_Ioc,
    div_le_iff₀ hn_pos, lt_div_iff₀ hn_pos]
  have hcast1 : (i : ℝ) + 1 = ((i + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hcast1, mul_comm u (n : ℝ), mul_comm v (n : ℝ),
    ← Nat.floor_lt hnu_nn, ← Nat.le_floor_iff hnv_nn]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩
    have hi1 : i + 1 ≤ ⌊(n : ℝ) * v⌋₊ := by omega
    have hle_n : ((i + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      calc ((i + 1 : ℕ) : ℝ) ≤ (n : ℝ) * v := (Nat.le_floor_iff hnv_nn).mp hi1
        _ ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hv hn_pos.le
        _ = (n : ℝ) := mul_one _
    exact ⟨Nat.cast_lt.mp (show (i : ℝ) < (n : ℝ) by push_cast at hle_n; linarith), by omega, hi1⟩

/-- For `0 ≤ u < v ≤ 1`, the index set `{i < n | (i + 1) / n ∈ (u, v]}` is eventually nonempty. -/
theorem eventually_filter_range_Ioc_nonempty {u v : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (hv : v ≤ 1) :
    ∀ᶠ n : ℕ in atTop,
      ((Finset.range n).filter (fun i : ℕ ↦ (((i : ℝ) + 1) / (n : ℝ)) ∈ Set.Ioc u v)).Nonempty := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (v - u))
  refine eventually_atTop.mpr ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnu_nn : 0 ≤ (n : ℝ) * u := mul_nonneg hn_pos.le hu
  have h2_lt : 2 < (n : ℝ) * (v - u) := by
    rw [← div_lt_iff₀ (sub_pos.mpr huv)]
    exact hN.trans_le (Nat.cast_le.mpr ((le_max_left N 1).trans hn))
  have hlt_floor : ⌊(n : ℝ) * u⌋₊ < ⌊(n : ℝ) * v⌋₊ := by
    rw [Nat.floor_lt hnu_nn]
    have h1 : ((⌊(n : ℝ) * u⌋₊ : ℕ) : ℝ) ≤ (n : ℝ) * u := Nat.floor_le hnu_nn
    have h2 : (n : ℝ) * v - 1 < ((⌊(n : ℝ) * v⌋₊ : ℕ) : ℝ) := Nat.sub_one_lt_floor _
    linarith
  rw [filter_range_Ioc_eq_Ico hn1 hu huv.le hv]; exact Finset.nonempty_Ico.mpr hlt_floor

/-- Asymptotic fraction of indices in `(u, v]`: `# {i < n | (i + 1) / n ∈ (u, v]} / n → v - u`. -/
theorem tendsto_card_filter_Ioc_div_nat {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    Tendsto (fun n : ℕ ↦
      (((Finset.range n).filter
        (fun i : ℕ ↦ (((i : ℝ) + 1) / (n : ℝ)) ∈ Set.Ioc u v)).card : ℝ) / (n : ℝ))
      atTop (𝓝 (v - u)) := by
  classical
  have hdom : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  refine tendsto_sub_nhds_zero_iff.mp (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using hdom.neg) hdom
    (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩))
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [filter_range_Ioc_eq_Ico hn hu huv hv, Nat.card_Ico,
      Nat.cast_sub (Nat.floor_le_floor (mul_le_mul_of_nonneg_left huv hn_pos.le)),
      ← mul_le_mul_iff_left₀ hn_pos]
    field_simp [hn_pos.ne']
    have hu2 : (⌊(n : ℝ) * u⌋₊ : ℝ) ≤ (n : ℝ) * u := Nat.floor_le (mul_nonneg hn_pos.le hu)
    have hv1 : (n : ℝ) * v - 1 < (⌊(n : ℝ) * v⌋₊ : ℝ) := Nat.sub_one_lt_floor _
    nlinarith
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [filter_range_Ioc_eq_Ico hn hu huv hv, Nat.card_Ico,
      Nat.cast_sub (Nat.floor_le_floor (mul_le_mul_of_nonneg_left huv hn_pos.le)),
      ← mul_le_mul_iff_left₀ hn_pos]
    field_simp [hn_pos.ne']
    have hu1 : (n : ℝ) * u - 1 < (⌊(n : ℝ) * u⌋₊ : ℝ) := Nat.sub_one_lt_floor _
    have hv2 : (⌊(n : ℝ) * v⌋₊ : ℝ) ≤ (n : ℝ) * v :=
      Nat.floor_le (mul_nonneg hn_pos.le (hu.trans huv))
    nlinarith

/-- If `n * ‖w n - 1‖ → 0` and `m n ≤ n`, then `(w n) ^ (m n) → 1` in `ℂ`. -/
private lemma tendsto_complex_pow_of_nat_mul_norm_sub_tendsto_zero {w : ℕ → ℂ} {m : ℕ → ℕ}
    (hm : ∀ n : ℕ, m n ≤ n)
    (hw : Tendsto (fun n : ℕ ↦ (n : ℝ) * ‖w n - 1‖) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ w n ^ m n) atTop (𝓝 1) := by
  have hdom : Tendsto (fun n : ℕ ↦ ((n : ℝ) * ‖w n - 1‖) * Real.exp ((n : ℝ) * ‖w n - 1‖))
      atTop (𝓝 0) := by
    simpa using hw.mul (Real.continuous_exp.continuousAt.tendsto.comp hw)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hdom)
  conv_lhs => rw [← one_pow (m n), ← geom_sum₂_mul (w n) 1 (m n)]
  rw [norm_mul, mul_comm]
  have hw_le : ‖w n‖ ≤ Real.exp ‖w n - 1‖ := by
    calc ‖w n‖ = ‖(w n - 1) + 1‖ := by ring_nf
      _ ≤ ‖w n - 1‖ + 1 := (norm_add_le _ _).trans_eq (by rw [norm_one])
      _ ≤ Real.exp ‖w n - 1‖ := by linarith [Real.add_one_le_exp ‖w n - 1‖]
  have hsum_le : ‖∑ j ∈ Finset.range (m n), w n ^ j * (1 : ℂ) ^ (m n - 1 - j)‖ ≤
      (n : ℝ) * Real.exp ((n : ℝ) * ‖w n - 1‖) := by
    calc ‖∑ j ∈ Finset.range (m n), w n ^ j * (1 : ℂ) ^ (m n - 1 - j)‖
        ≤ ∑ j ∈ Finset.range (m n), ‖w n‖ ^ j :=
          (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ by
            rw [norm_mul, norm_pow, one_pow, norm_one, mul_one])
      _ ≤ ∑ _ ∈ Finset.range (m n), Real.exp ((n : ℝ) * ‖w n - 1‖) :=
          Finset.sum_le_sum fun j hj ↦ (pow_le_pow_left₀ (norm_nonneg _) hw_le j).trans
            ((pow_le_pow_right₀ (Real.one_le_exp (norm_nonneg _))
              ((Finset.mem_range.mp hj).le.trans (hm n))).trans_eq
              (by rw [← Real.exp_nat_mul, mul_comm]))
      _ ≤ (n : ℝ) * Real.exp ((n : ℝ) * ‖w n - 1‖) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hm n)) (Real.exp_pos _).le
  exact (mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)).trans_eq (by ring)

private lemma finset_prod_le_one {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hg0 : ∀ i ∈ s, 0 ≤ g i) (hg1 : ∀ i ∈ s, g i ≤ 1) : ∏ i ∈ s, g i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (mul_le_mul (hg1 a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hg0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hg1 i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hg0 i (Finset.mem_insert_of_mem hi))
      zero_le_one).trans_eq (one_mul _)

private lemma integrable_and_integral_finset_sum {Ω α : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s : Finset α) (g : α → Ω → ℝ)
    (hg : ∀ a ∈ s, Integrable (g a) P) :
    Integrable (fun ω ↦ ∑ a ∈ s, g a ω) P ∧
      ∫ ω, (∑ a ∈ s, g a ω) ∂P = ∑ a ∈ s, ∫ ω, g a ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_int : Integrable (g a) P := hg a (Finset.mem_insert_self a s)
    obtain ⟨hs_int, hs_eq⟩ := ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)
    simp only [Finset.sum_insert ha]
    exact ⟨ha_int.add hs_int, (integral_add ha_int hs_int).trans (congrArg _ hs_eq)⟩

/-- Monotone ordering and `[0, 1]` containment for disjoint ordered intervals `(a_r, b_r]`. -/
theorem interval_fin_order {k : ℕ} (hk : 1 ≤ k) {a_int b_int : Fin k → ℝ}
    (ha0 : 0 ≤ a_int ⟨0, by omega⟩) (hab : ∀ r : Fin k, a_int r < b_int r)
    (hdisj : ∀ (r : Fin k) (hr : r.1 + 1 < k), b_int r ≤ a_int ⟨r.1 + 1, hr⟩)
    (hb1 : b_int ⟨k - 1, by omega⟩ ≤ 1) :
    (∀ r₁ r₂ : Fin k, r₁.1 < r₂.1 → b_int r₁ ≤ a_int r₂) ∧
      (∀ r : Fin k, 0 ≤ a_int r) ∧ (∀ r : Fin k, b_int r ≤ 1) := by
  have h_order : ∀ r₁ r₂ : Fin k, r₁.1 < r₂.1 → b_int r₁ ≤ a_int r₂ := fun r₁ r₂ hlt ↦ by
    have haux : ∀ m₂ (hm₂ : m₂ < k), r₁.1 + 1 ≤ m₂ → b_int r₁ ≤ a_int ⟨m₂, hm₂⟩ := by
      intro m₂ hm₂ hle
      induction m₂, hle using Nat.le_induction with
      | base => exact hdisj r₁ hm₂
      | succ m hm ih =>
        have hm' : m < k := by omega
        exact (ih hm').trans ((hab ⟨m, hm'⟩).le.trans (hdisj ⟨m, hm'⟩ hm₂))
    exact haux r₂.1 r₂.2 hlt
  refine ⟨h_order, fun r ↦ ?_, fun r ↦ ?_⟩
  · rcases eq_or_lt_of_le (Nat.zero_le r.1) with h0 | hpos
    · rw [show r = ⟨0, by omega⟩ from Fin.ext h0.symm]; exact ha0
    · exact ha0.trans ((hab ⟨0, by omega⟩).le.trans (h_order ⟨0, by omega⟩ r hpos))
  · rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt r.2) with hlast | hlt
    · rw [show r = ⟨k - 1, by omega⟩ from Fin.ext hlast]; exact hb1
    · exact (h_order r ⟨k - 1, by omega⟩ hlt).trans ((hab ⟨k - 1, by omega⟩).le.trans hb1)

/-- Product formula `P(∀ i ∈ J, W i ≤ u) = F(u)^{#J}` for i.i.d. random variables. -/
theorem probReal_forall_mem_Iic_eq_pow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℕ → Ω → ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hW_meas : ∀ i : ℕ, Measurable (W i)) (hW_indep : iIndepFun W P)
    (hW_law : ∀ i : ℕ, HasLaw (W i) μ P) (J : Finset ℕ) (u : ℝ) :
    P.real {ω | ∀ i ∈ J, W i ω ≤ u} = (cdf μ u) ^ J.card := by
  let ind : ℝ → ℝ := (Set.Iic u).indicator (fun _ ↦ 1)
  have hmeas : MeasurableSet {ω | ∀ i ∈ J, W i ω ≤ u} := by
    rw [show {ω | ∀ i ∈ J, W i ω ≤ u} = ⋂ i ∈ J, (W i) ⁻¹' Set.Iic u by ext ω; simp]
    exact Finset.measurableSet_biInter _ fun i _ ↦ (hW_meas i) measurableSet_Iic
  rw [← mul_one (P.real _), ← smul_eq_mul, ← integral_indicator_const (1 : ℝ) hmeas]
  have hind_prod : ∀ ω : Ω,
      {ω' | ∀ i ∈ J, W i ω' ≤ u}.indicator (fun _ ↦ (1 : ℝ)) ω = ∏ i ∈ J, (ind ∘ W i) ω := by
    intro ω; by_cases hω : ω ∈ {ω' | ∀ i ∈ J, W i ω' ≤ u}
    · rw [Set.indicator_of_mem hω]; dsimp only [ind, Function.comp_apply]
      exact (Finset.prod_eq_one fun i hi ↦
        Set.indicator_of_mem (show W i ω ∈ Set.Iic u from hω i hi) _).symm
    · rw [Set.indicator_of_notMem hω]; simp only [Set.mem_ofPred_eq, not_forall] at hω
      obtain ⟨i, hi, hgt⟩ := hω; dsimp only [ind, Function.comp_apply]
      exact (Finset.prod_eq_zero hi
        (Set.indicator_of_notMem (show W i ω ∉ Set.Iic u from hgt) _)).symm
  simp_rw [hind_prod]
  rw [integral_finset_prod_of_iIndepFun
    (hW_indep.comp (fun _ ↦ ind) (fun _ ↦ measurable_const.indicator measurableSet_Iic))
    (fun i ↦ (measurable_const.indicator measurableSet_Iic).comp (hW_meas i)) J]
  have hfac : ∀ i ∈ J, ∫ ω, (ind ∘ W i) ω ∂P = cdf μ u := fun i _ ↦ by
    rw [show (ind ∘ W i) = ((W i) ⁻¹' Set.Iic u).indicator (fun _ ↦ (1 : ℝ)) from rfl,
      integral_indicator_const (1 : ℝ) ((hW_meas i) measurableSet_Iic),
      smul_eq_mul, mul_one, Measure.real_def,
      ← Measure.map_apply (hW_meas i) measurableSet_Iic,
      (hW_law i).map_eq, ← Measure.real_def, ← cdf_eq_real]
  rw [Finset.prod_congr rfl hfac, Finset.prod_const]

/-- Limit of `P(∀ i ∈ J_n, W i ≤ u_n(x))` when `#J_n / n → L` and `0 < cdf G x`. -/
theorem tendsto_probReal_forall_Iic_threshold {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℕ → Ω → ℝ} {μ G : Measure ℝ}
    {a b : ℕ → ℝ} (hmax : InMaxDomainOfAttractionAlong μ G (fun n ↦ (a n)⁻¹) b)
    (hW_meas : ∀ i : ℕ, Measurable (W i))
    (hW_indep : iIndepFun W P) (hW_law : ∀ i : ℕ, HasLaw (W i) μ P)
    (J : ℕ → Finset ℕ) {L x : ℝ} (hcont : ContinuousAt (cdf G) x)
    (hJ_frac : Tendsto (fun n : ℕ ↦ ((J n).card : ℝ) / (n : ℝ)) atTop (𝓝 L))
    (hx : 0 < cdf G x) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ∀ i ∈ J n, W i ω ≤ threshold a b n x})
      atTop (𝓝 (Real.exp (L * Real.log (cdf G x)))) := by
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_of_hasLaw (hW_meas 0) (hW_law 0)
  obtain ⟨_, _, _, hlim⟩ := inMaxDomainOfAttractionAlong_iff.mp hmax
  have hpow_lim : Tendsto (fun n : ℕ ↦ (cdf μ (threshold a b n x)) ^ n) atTop (𝓝 (cdf G x)) :=
    (hlim x hcont).congr fun n ↦ by rw [threshold_def, add_comm]
  have hexp_lim := Real.continuous_exp.continuousAt.tendsto.comp
    (hJ_frac.mul ((Real.continuousAt_log hx.ne').tendsto.comp hpow_lim))
  refine hexp_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1,
    hpow_lim.eventually (Ioi_mem_nhds (half_lt_self hx))] with n hn1 hp_pos
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcdf_pos : 0 < cdf μ (threshold a b n x) := by
    by_contra! hle
    rw [le_antisymm hle (cdf_nonneg μ _), zero_pow (by omega)] at hp_pos; linarith [half_pos hx]
  have hmul : (((J n).card : ℝ) / (n : ℝ)) * ((n : ℝ) * Real.log (cdf μ (threshold a b n x))) =
      ((J n).card : ℝ) * Real.log (cdf μ (threshold a b n x)) := by field_simp [hn_ne]
  dsimp only [Function.comp_apply]
  rw [probReal_forall_mem_Iic_eq_pow hW_meas hW_indep hW_law,
    Real.log_pow, hmul, ← Real.log_pow, Real.exp_log (pow_pos hcdf_pos _)]

/-- Lemma 2.8 (lines 285–293 of `arXiv:2312.09499`): for `1 ≤ k` and disjoint ordered intervals
`(a_int r, b_int r] ⊆ (0, 1]`, the joint probability
`P(∀ r, M_n^X(a_int r, b_int r] ≤ u_n(x), S_n / √n ≤ y)` converges as `n → ∞` to
`(∏ r, G(x)^{b_int r - a_int r}) * Φ(y)`. -/
theorem lemma_2_8_disjoint_interval_max_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {μ G : Measure ℝ} {a b : ℕ → ℝ}
    (h : IsStandardIIDMaxDomain P X μ G a b)
    {k : ℕ} (hk : 1 ≤ k) {a_int b_int : Fin k → ℝ}
    (ha0 : 0 ≤ a_int ⟨0, by omega⟩)
    (hab : ∀ r : Fin k, a_int r < b_int r)
    (hdisj : ∀ (r : Fin k) (hr : r.1 + 1 < k), b_int r ≤ a_int ⟨r.1 + 1, hr⟩)
    (hb1 : b_int ⟨k - 1, by omega⟩ ≤ 1)
    (x y : ℝ) :
    Tendsto (fun n : ℕ ↦
      P.real {ω | (∀ r : Fin k, intervalMax X n (a_int r) (b_int r) ω ≤ threshold a b n x) ∧
        partialSum X n ω / Real.sqrt (n : ℝ) ≤ y})
      atTop (𝓝 ((∏ r : Fin k, (cdf G x) ^ (b_int r - a_int r)) * cdf (gaussianReal 0 1) y)) := by
  classical
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  let _ : IsNonDegenerateLaw G := h.admissibleEVD.isNonDegenerateLaw
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_of_hasLaw (h.measurable 0) (h.hasLaw 0)
  obtain ⟨h_order, ha_nn, hb_le1⟩ := interval_fin_order hk ha0 hab hdisj hb1
  let I : ℕ → Fin k → Finset ℕ := fun n r ↦
    (Finset.range n).filter (fun i : ℕ ↦ (((i : ℝ) + 1) / (n : ℝ)) ∈ Set.Ioc (a_int r) (b_int r))
  let J : ℕ → Finset ℕ := fun n ↦ Finset.biUnion Finset.univ (I n)
  have hJ_sub : ∀ n : ℕ, J n ⊆ Finset.range n := fun n i hi ↦ by
    rcases Finset.mem_biUnion.mp hi with ⟨r, _, hr⟩; exact (Finset.mem_filter.mp hr).1
  have hI_disj : ∀ (n : ℕ) (r₁ r₂ : Fin k), r₁ ≠ r₂ → Disjoint (I n r₁) (I n r₂) := by
    intro n r₁ r₂ hne; rw [Finset.disjoint_left]; intro i hi1 hi2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact (h_order r₁ r₂ hlt).not_gt
        ((Finset.mem_filter.mp hi2).2.1.trans_le (Finset.mem_filter.mp hi1).2.2)
    · exact (h_order r₂ r₁ hgt).not_gt
        ((Finset.mem_filter.mp hi1).2.1.trans_le (Finset.mem_filter.mp hi2).2.2)
  have hJ_card : ∀ n : ℕ, (J n).card = ∑ r : Fin k, (I n r).card := fun n ↦
    Finset.card_biUnion fun r₁ _ r₂ _ hne ↦ hI_disj n r₁ r₂ hne
  let L : ℝ := ∑ r : Fin k, (b_int r - a_int r)
  have hL_pos : 0 < L := lt_of_lt_of_le (sub_pos.mpr (hab ⟨0, by omega⟩))
    (Finset.single_le_sum (f := fun r : Fin k ↦ b_int r - a_int r)
      (fun r _ ↦ sub_nonneg.mpr (hab r).le) (Finset.mem_univ (⟨0, by omega⟩ : Fin k)))
  have hsum_tendsto : ∀ s : Finset (Fin k),
      Tendsto (fun n : ℕ ↦ ∑ r ∈ s, (((I n r).card : ℝ) / (n : ℝ)))
        atTop (𝓝 (∑ r ∈ s, (b_int r - a_int r))) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert r s hr ih =>
      simp only [Finset.sum_insert hr]
      exact (tendsto_card_filter_Ioc_div_nat (ha_nn r) (hab r).le (hb_le1 r)).add ih
  have hJ_frac : Tendsto (fun n : ℕ ↦ ((J n).card : ℝ) / (n : ℝ)) atTop (𝓝 L) :=
    (hsum_tendsto Finset.univ).congr fun n ↦ by rw [hJ_card n, Nat.cast_sum, Finset.sum_div]
  let A : ℕ → Set Ω := fun n ↦ {ω | ∀ i ∈ J n, X i ω ≤ threshold a b n x}
  let B : ℕ → Set Ω := fun n ↦ {ω | partialSum X n ω / Real.sqrt (n : ℝ) ≤ y}
  have hA_meas : ∀ n : ℕ, MeasurableSet (A n) := fun n ↦ by
    rw [show A n = ⋂ i ∈ J n, (X i) ⁻¹' Set.Iic (threshold a b n x) by ext ω; simp [A]]
    exact Finset.measurableSet_biInter _ fun i _ ↦ (h.measurable i) measurableSet_Iic
  have hB_meas : ∀ n : ℕ, MeasurableSet (B n) := fun n ↦
    ((Finset.measurable_fun_sum (Finset.range n) fun i _ ↦
      h.measurable i).div_const _) measurableSet_Iic
  have hA_prob : ∀ n : ℕ, P.real (A n) = (cdf μ (threshold a b n x)) ^ (J n).card := fun n ↦
    probReal_forall_mem_Iic_eq_pow h.measurable h.indep h.hasLaw (J n) (threshold a b n x)
  have h_ev_eq : ∀ᶠ n : ℕ in atTop,
      P.real {ω | (∀ r : Fin k, intervalMax X n (a_int r) (b_int r) ω ≤ threshold a b n x) ∧
        partialSum X n ω / Real.sqrt (n : ℝ) ≤ y} = P.real (A n ∩ B n) := by
    filter_upwards [eventually_all.mpr fun r ↦
      eventually_filter_range_Ioc_nonempty (ha_nn r) (hab r) (hb_le1 r)] with n hne
    congr 1; ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, A, B, J, Finset.mem_biUnion,
      Finset.mem_univ, true_and]
    refine and_congr_left' ⟨fun hall i ⟨r, hr⟩ ↦ ?_, fun hall r ↦ ?_⟩
    · exact (intervalMax_le_iff X (hne r) ω).mp (hall r) i
        (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp hr).2
    · exact (intervalMax_le_iff X (hne r) ω).mpr fun i hi1 hi2 ↦
        hall i ⟨r, Finset.mem_filter.mpr ⟨hi1, hi2⟩⟩
  obtain ⟨_, _, _, hlim⟩ := inMaxDomainOfAttractionAlong_iff.mp h.maxDomain
  have hpow_lim : Tendsto (fun n : ℕ ↦ (cdf μ (threshold a b n x)) ^ n) atTop (𝓝 (cdf G x)) :=
    (hlim x (h.admissibleEVD.continuous_cdf.continuousAt)).congr fun n ↦ by
      rw [threshold_def, add_comm]
  rcases eq_or_lt_of_le (cdf_nonneg G x) with hx0 | hx_pos
  · rw [← hx0] at hpow_lim ⊢
    rw [Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin k))
      (Real.zero_rpow (sub_pos.mpr (hab ⟨0, by omega⟩)).ne'), zero_mul]
    obtain ⟨M, hM⟩ := exists_nat_gt (2 / L)
    have hM1 : 1 ≤ M := by
      have : (0 : ℝ) < M := (by positivity : 0 < 2 / L).trans hM
      exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast this)
    have hA_pow_M : Tendsto (fun n : ℕ ↦ (P.real (A n)) ^ M) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ pow_nonneg measureReal_nonneg M)
        ?_ hpow_lim
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
        (hJ_frac.eventually (Ioi_mem_nhds (half_lt_self hL_pos)))
      filter_upwards [eventually_ge_atTop (max N₁ 1)] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hcard_ge : n ≤ M * (J n).card := by
        have h1 := (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hn_pos).mp
          (hN₁ n ((le_max_left N₁ 1).trans hn))
        have hM' : 2 < (M : ℝ) * L := (div_lt_iff₀ hL_pos).mp hM
        have h3 : (n : ℝ) ≤ (M : ℝ) * ((J n).card : ℝ) := by nlinarith
        exact_mod_cast h3
      rw [hA_prob n, ← pow_mul, mul_comm]
      exact pow_le_pow_of_le_one (cdf_nonneg μ _) (cdf_le_one μ _) hcard_ge
    have hA_zero : Tendsto (fun n : ℕ ↦ P.real (A n)) atTop (𝓝 0) := by
      have hroot := hA_pow_M.rpow_const (Or.inr (by positivity : 0 ≤ (M : ℝ)⁻¹))
      rw [Real.zero_rpow (by positivity)] at hroot
      refine hroot.congr fun n ↦ ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul measureReal_nonneg,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hA_zero
    filter_upwards [h_ev_eq] with n hn; rw [hn]; exact measureReal_mono Set.inter_subset_left
  · have hA_lim : Tendsto (fun n : ℕ ↦ P.real (A n)) atTop
        (𝓝 (∏ r : Fin k, (cdf G x) ^ (b_int r - a_int r))) := by
      have heq : Real.exp (L * Real.log (cdf G x)) =
          ∏ r : Fin k, (cdf G x) ^ (b_int r - a_int r) := by
        dsimp only [L]; rw [Finset.sum_mul, Real.exp_sum]
        exact Finset.prod_congr rfl fun r _ ↦ by rw [mul_comm, Real.rpow_def_of_pos hx_pos]
      rw [← heq]
      exact tendsto_probReal_forall_Iic_threshold h.maxDomain h.measurable h.indep h.hasLaw
        J h.admissibleEVD.continuous_cdf.continuousAt hJ_frac hx_pos
    have hprod_pos : 0 < ∏ r : Fin k, (cdf G x) ^ (b_int r - a_int r) :=
      Finset.prod_pos fun r _ ↦ Real.rpow_pos_of_pos hx_pos _
    obtain ⟨N_A, hN_A⟩ := eventually_atTop.mp
      (hA_lim.eventually (Ioi_mem_nhds (half_lt_self hprod_pos)))
    let S_norm : ℕ → Ω → ℝ := fun n ω ↦ partialSum X n ω / Real.sqrt (n : ℝ)
    have hS_meas : ∀ n : ℕ, Measurable (S_norm n) := fun n ↦
      (Finset.measurable_fun_sum (Finset.range n) fun i _ ↦ h.measurable i).div_const _
    let ν : ℕ → Measure ℝ := fun n ↦
      if hnA : 0 < P.real (A n) then
        ((ENNReal.ofReal (P.real (A n)))⁻¹ • P.restrict (A n)).map (S_norm n)
      else gaussianReal 0 1
    have hν_eq : ∀ n : ℕ, 0 < P.real (A n) →
        ν n = ((ENNReal.ofReal (P.real (A n)))⁻¹ • P.restrict (A n)).map (S_norm n) :=
      fun n hnA ↦ dite_eq_left hnA
    have hν_prob : ∀ n : ℕ, IsProbabilityMeasure (ν n) := fun n ↦ by
      by_cases hnA : 0 < P.real (A n)
      · rw [hν_eq n hnA]; refine ⟨?_⟩
        rw [Measure.map_apply (hS_meas n) MeasurableSet.univ, Set.preimage_univ,
          smul_apply, Measure.restrict_apply_univ, smul_eq_mul, Measure.real_def,
          ENNReal.ofReal_toReal (measure_ne_top P _),
          ENNReal.inv_mul_cancel (fun h0 ↦ by
            have : P.real (A n) = 0 := by rw [Measure.real_def, h0, ENNReal.toReal_zero]
            linarith) (measure_ne_top P _)]
      · dsimp only [ν]; rw [dite_eq_right_iff.mpr fun h ↦ False.elim (hnA h)]; infer_instance
    have hz_sq_int : Integrable (fun z : ℝ ↦ z ^ 2) μ :=
      ((⟨measurable_id.aemeasurable, (h.measurable 0).aemeasurable,
        by rw [Measure.map_id, (h.hasLaw 0).map_eq]⟩ :
          IdentDistrib id (X 0) μ P).memLp_iff.mpr h.memLp_two).integrable_sq
    have hz_abs_int : Integrable (fun z : ℝ ↦ |z|) μ :=
      ((integrable_const (1 : ℝ)).add hz_sq_int).mono' (by fun_prop) (ae_of_all _ fun z ↦ by
        dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_abs]
        nlinarith [sq_nonneg (|z| - 1), sq_abs z])
    have h_exp_int : ∀ s : ℝ,
        Integrable (fun z : ℝ ↦ Complex.exp (Complex.I * ↑s * ↑z)) μ := fun s ↦
      Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (ae_of_all _ fun z ↦ by
        rw [show Complex.I * ↑s * ↑z = Complex.I * ↑(s * z) by push_cast; ring,
          Complex.norm_exp_I_mul_ofReal])
    have h_set_bound : ∀ (s : ℝ) (S : Set ℝ), MeasurableSet S →
        ‖(∫ z in S, Complex.exp (Complex.I * ↑s * ↑z) ∂μ) - (μ.real S : ℂ)‖ ≤
          |s| * ∫ z in S, |z| ∂μ := fun s S hS ↦ by
      have hS_int : (μ.real S : ℂ) = ∫ _ in S, (1 : ℂ) ∂μ := by
        rw [setIntegral_const, Complex.real_smul, mul_one, Measure.real_def]
      rw [hS_int, ← integral_sub (h_exp_int s).integrableOn
        (integrableOn_const (hs := measure_ne_top μ _)), ← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans
        (setIntegral_mono_on ((h_exp_int s).sub (integrable_const (1 : ℂ))).norm.integrableOn
          (hz_abs_int.const_mul _).integrableOn hS fun z _ ↦ ?_)
      rw [show Complex.I * ↑s * ↑z = Complex.I * ↑(s * z) by push_cast; ring]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq (by rw [Real.norm_eq_abs, abs_mul])
    have hν_char : ∀ t : ℝ, Tendsto (fun n : ℕ ↦ charFun (ν n) t)
        atTop (𝓝 (charFun (gaussianReal 0 1) t)) := fun t ↦ by
      let ψ : ℕ → ℂ := fun n ↦
        ∫ z in Set.Iic (threshold a b n x),
          Complex.exp (Complex.I * ↑(t / Real.sqrt (n : ℝ)) * ↑z) ∂μ
      have h_std_char : Tendsto (fun n : ℕ ↦ (charFun μ (t / Real.sqrt (n : ℝ))) ^ n)
          atTop (𝓝 (charFun (gaussianReal 0 1) t)) := by
        have hclt := tendstoInDistribution_inv_sqrt_mul_sum
          (⟨measurable_id.aemeasurable, Measure.map_id⟩ :
            HasLaw id (gaussianReal 0 1) (gaussianReal 0 1))
          h.integral_eq_zero h.integral_sq_eq_one h.indep
          (fun m ↦ (h.hasLaw m).identDistrib (h.hasLaw 0))
        have hclt_cf := hclt.tendsto_charFun t; rw [Measure.map_id] at hclt_cf
        refine hclt_cf.congr' (eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩)
        dsimp only [Function.comp_apply]
        rw [charFun_apply_real, integral_map ((Finset.measurable_fun_sum (Finset.range n) fun m _ ↦
            h.measurable m).const_mul _).aemeasurable
            (Continuous.aestronglyMeasurable (by fun_prop))]
        let g_cf : ℝ → ℂ := fun z ↦ Complex.exp (↑(t / Real.sqrt (n : ℝ)) * ↑z * Complex.I)
        have hg_cf_cont : Continuous g_cf := by fun_prop
        have hprod : ∀ ω : Ω,
            Complex.exp (↑t * ↑((Real.sqrt (n : ℝ))⁻¹ * ∑ m ∈ Finset.range n, X m ω) * Complex.I) =
              ∏ m ∈ Finset.range n, (g_cf ∘ X m) ω := fun ω ↦ by
          dsimp only [g_cf, Function.comp_apply]; rw [← Complex.exp_sum]; congr 1; push_cast
          rw [← Finset.sum_mul, ← Finset.mul_sum, div_eq_mul_inv]; ring
        simp_rw [hprod]
        rw [integral_finset_prod_of_iIndepFun
          (h.indep.comp (fun _ ↦ g_cf) (fun _ ↦ hg_cf_cont.measurable))
          (fun m ↦ hg_cf_cont.measurable.comp (h.measurable m)) (Finset.range n)]
        have hfac : ∀ m ∈ Finset.range n, ∫ ω, (g_cf ∘ X m) ω ∂P =
            charFun μ (t / Real.sqrt (n : ℝ)) := fun m _ ↦ by
          dsimp only [Function.comp_apply]
          rw [← integral_map (h.measurable m).aemeasurable hg_cf_cont.aestronglyMeasurable,
            (h.hasLaw m).map_eq, charFun_apply_real]
        rw [Finset.prod_congr rfl hfac, Finset.prod_const, Finset.card_range]
      have hden_lim : Tendsto (fun n : ℕ ↦
          ‖(cdf μ (threshold a b n x) : ℂ) * charFun μ (t / Real.sqrt (n : ℝ))‖) atTop (𝓝 1) := by
        have hcdf1 : Tendsto (fun n : ℕ ↦ (cdf μ (threshold a b n x) : ℂ)) atTop (𝓝 1) := by
          have h0 : Tendsto (fun n : ℕ ↦ cdf μ (threshold a b n x)) atTop (𝓝 1) := by
            have h1 := (tendsto_mul_one_sub_cdf_threshold h.maxDomain hx_pos).mul
              (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
            rw [mul_zero] at h1
            have h2 := tendsto_const_nhds (x := (1 : ℝ)).sub h1; rw [sub_zero] at h2
            refine h2.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
            have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            dsimp only [Function.comp_apply]; field_simp [hn0]; ring
          exact (Complex.continuous_ofReal.continuousAt.tendsto.comp h0).congr fun _ ↦ rfl
        have hcf1 : Tendsto (fun n : ℕ ↦ charFun μ (t / Real.sqrt (n : ℝ))) atTop (𝓝 1) := by
          have h1 : (1 : ℂ) = ∫ _ : ℝ, (1 : ℂ) ∂μ := by simp
          rw [h1]; simp_rw [charFun_apply_real]
          refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
            (Eventually.of_forall fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop))
            (Eventually.of_forall fun m ↦ ae_of_all _ fun z ↦ by
              rw [show ↑(t / Real.sqrt (m : ℝ)) * ↑z * Complex.I =
                    Complex.I * ↑((t / Real.sqrt (m : ℝ)) * z) by push_cast; ring,
                  Complex.norm_exp_I_mul_ofReal])
            (integrable_const (1 : ℝ)) (ae_of_all _ fun z ↦ ?_)
          have ht0 :
              Tendsto (fun n : ℕ ↦ ↑(t / Real.sqrt (n : ℝ)) * ↑z * Complex.I) atTop (𝓝 0) := by
            have h0 := ((tendsto_const_nhds (x := t)).div_atTop
              (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).mul_const z
            rw [zero_mul] at h0
            simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp h0).mul_const Complex.I
          have hexp0 := (Complex.continuous_exp.continuousAt.tendsto.comp ht0).congr fun _ ↦ rfl
          rwa [Complex.exp_zero] at hexp0
        simpa using (hcdf1.mul hcf1).norm
      let ratio : ℕ → ℂ := fun n ↦
        ψ n / ((cdf μ (threshold a b n x) : ℂ) * charFun μ (t / Real.sqrt (n : ℝ)))
      have h_ratio_pow : Tendsto (fun n : ℕ ↦ (ratio n) ^ (J n).card) atTop (𝓝 1) := by
        refine tendsto_complex_pow_of_nat_mul_norm_sub_tendsto_zero
          (fun n ↦ (Finset.card_le_card (hJ_sub n)).trans_eq (Finset.card_range n)) ?_
        have h_num_diff : Tendsto (fun n : ℕ ↦
            (n : ℝ) * ‖ψ n - (cdf μ (threshold a b n x) : ℂ) * charFun μ (t / Real.sqrt (n : ℝ))‖)
            atTop (𝓝 0) := by
          let I1 : ℕ → ℂ := fun n ↦ ∫ z in Set.Ioi (threshold a b n x),
            Complex.exp (Complex.I * ↑(t / Real.sqrt (n : ℝ)) * ↑z) ∂μ
          let p : ℕ → ℝ := fun n ↦ μ.real (Set.Ioi (threshold a b n x))
          have hp_eq : ∀ n : ℕ, p n = 1 - cdf μ (threshold a b n x) := fun n ↦ by
            have hcompl : Set.Ioi (threshold a b n x) = (Set.Iic (threshold a b n x))ᶜ := by
              ext z; simp
            dsimp only [p]; rw [hcompl, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real]
          have hnp : Tendsto (fun n : ℕ ↦ (n : ℝ) * p n) atTop (𝓝 (-Real.log (cdf G x))) :=
            (tendsto_mul_one_sub_cdf_threshold h.maxDomain hx_pos).congr fun n ↦ by rw [hp_eq n]
          have hp_zero : Tendsto p atTop (𝓝 0) := by
            have h1 := hnp.mul (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
            rw [mul_zero] at h1; refine h1.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
            have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            dsimp only [Function.comp_apply]; field_simp [hn0]
          have h_alg : ∀ n : ℕ,
              ψ n - (cdf μ (threshold a b n x) : ℂ) * charFun μ (t / Real.sqrt (n : ℝ)) =
                (p n : ℂ) * (ψ n - (cdf μ (threshold a b n x) : ℂ)) -
                  (cdf μ (threshold a b n x) : ℂ) * (I1 n - (p n : ℂ)) := fun n ↦ by
            have hcf_split : charFun μ (t / Real.sqrt (n : ℝ)) = ψ n + I1 n := by
              have h_int_cf : Integrable
                  (fun z : ℝ ↦ Complex.exp (↑(t / Real.sqrt (n : ℝ)) * ↑z * Complex.I)) μ :=
                Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
                  (ae_of_all _ fun z ↦ by
                    rw [show ↑(t / Real.sqrt (n : ℝ)) * ↑z * Complex.I =
                          Complex.I * ↑((t / Real.sqrt (n : ℝ)) * z) by push_cast; ring,
                        Complex.norm_exp_I_mul_ofReal])
              rw [charFun_apply_real, ← setIntegral_univ,
                show (Set.univ : Set ℝ) =
                    Set.Iic (threshold a b n x) ∪ Set.Ioi (threshold a b n x) from
                  Set.Iic_union_Ioi.symm,
                setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
                  h_int_cf.integrableOn h_int_cf.integrableOn]
              refine congrArg₂ (· + ·) ?_ ?_ <;> refine setIntegral_congr_fun
                (by first | exact measurableSet_Iic | exact measurableSet_Ioi)
                fun z _ ↦ ?_ <;> (congr 1; push_cast; ring)
            have hcdf_p : (cdf μ (threshold a b n x) : ℂ) = 1 - (p n : ℂ) := by
              rw [hp_eq n]; push_cast; ring
            rw [hcf_split, hcdf_p]; ring
          have hI0_zero : Tendsto (fun n : ℕ ↦ ‖ψ n - (cdf μ (threshold a b n x) : ℂ)‖)
              atTop (𝓝 0) := by
            have hdom : Tendsto (fun n : ℕ ↦ (|t| / Real.sqrt (n : ℝ)) * ∫ z, |z| ∂μ)
                atTop (𝓝 0) := by
              simpa using ((tendsto_const_nhds.div_atTop
                (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).mul
                tendsto_const_nhds)
            refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hdom
            rw [cdf_eq_real]
            calc ‖ψ n - (μ.real (Set.Iic (threshold a b n x)) : ℂ)‖
                ≤ |t / Real.sqrt (n : ℝ)| * ∫ z in Set.Iic (threshold a b n x), |z| ∂μ :=
                  h_set_bound _ _ measurableSet_Iic
              _ ≤ (|t| / Real.sqrt (n : ℝ)) * ∫ z, |z| ∂μ := by
                  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
                  exact mul_le_mul_of_nonneg_left
                    (setIntegral_le_integral hz_abs_int (ae_of_all _ fun _ ↦ abs_nonneg _))
                    (by positivity)
          have hI1_zero : Tendsto (fun n : ℕ ↦ (n : ℝ) * ‖I1 n - (p n : ℂ)‖) atTop (𝓝 0) := by
            have hsq_zero : Tendsto (fun n : ℕ ↦ ∫ z in Set.Ioi (threshold a b n x), z ^ 2 ∂μ)
                atTop (𝓝 0) := by
              refine hz_sq_int.tendsto_setIntegral_nhds_zero ?_
              have hp_enn : (⇑μ ∘ fun n : ℕ ↦ Set.Ioi (threshold a b n x)) =
                  fun n : ℕ ↦ ENNReal.ofReal (p n) := by
                ext n; dsimp only [Function.comp_apply, p]
                rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
              rw [hp_enn, ← ENNReal.ofReal_zero]
              exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hp_zero
            rw [Metric.tendsto_nhds]; intro ε hε
            let B : ℝ := -Real.log (cdf G x) + 1
            have hB_pos : 0 < B := by
              have : 0 ≤ -Real.log (cdf G x) :=
                neg_nonneg.mpr (Real.log_nonpos (cdf_nonneg G x) (cdf_le_one G x))
              dsimp only [B]; linarith
            let δ : ℝ := ε / (3 * (|t| + 1) * B)
            have hδ_pos : 0 < δ := by positivity
            obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
              (hnp.eventually
                (Iio_mem_nhds (by dsimp only [B]; linarith : -Real.log (cdf G x) < B)))
            obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
              (hsq_zero.eventually (Iio_mem_nhds (by positivity : 0 < ε * δ / (3 * (|t| + 1)))))
            filter_upwards [eventually_ge_atTop (max (max N₁ N₂) 1)] with n hn
            have hn1 : 1 ≤ n := (le_max_right _ 1).trans hn
            have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
            rw [Real.dist_eq, sub_zero,
              abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (norm_nonneg _))]
            let M : ℝ := δ * Real.sqrt (n : ℝ)
            have hM_pos : 0 < M := mul_pos hδ_pos hsn_pos
            have habs_split : ∫ z in Set.Ioi (threshold a b n x), |z| ∂μ ≤
                M * p n + M⁻¹ * ∫ z in Set.Ioi (threshold a b n x), z ^ 2 ∂μ := by
              calc ∫ z in Set.Ioi (threshold a b n x), |z| ∂μ
                  ≤ ∫ z in Set.Ioi (threshold a b n x), (M + M⁻¹ * z ^ 2) ∂μ :=
                    setIntegral_mono_on hz_abs_int.integrableOn
                      ((integrableOn_const (hs := measure_ne_top μ _)).add
                        (hz_sq_int.const_mul _).integrableOn) measurableSet_Ioi fun z _ ↦ by
                      rw [← mul_le_mul_iff_left₀ hM_pos]
                      nlinarith [sq_nonneg (|z| - M), sq_abs z, mul_inv_cancel₀ hM_pos.ne']
                _ = M * p n + M⁻¹ * ∫ z in Set.Ioi (threshold a b n x), z ^ 2 ∂μ := by
                    rw [integral_add (integrableOn_const (hs := measure_ne_top μ _))
                      (hz_sq_int.const_mul _).integrableOn,
                      setIntegral_const, smul_eq_mul, mul_comm (p n), integral_const_mul]
            have hnp_lt : (n : ℝ) * p n < B :=
              hN₁ n (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn))
            have hsq_lt : ∫ z in Set.Ioi (threshold a b n x), z ^ 2 ∂μ <
                ε * δ / (3 * (|t| + 1)) :=
              hN₂ n (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn))
            have hnorm_le := (h_set_bound (t / Real.sqrt (n : ℝ))
              (Set.Ioi (threshold a b n x)) measurableSet_Ioi).trans
              (mul_le_mul_of_nonneg_left habs_split (abs_nonneg _))
            rw [abs_div, abs_of_nonneg hsn_pos.le] at hnorm_le
            have hsq_n : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
              Real.mul_self_sqrt (Nat.cast_nonneg n)
            have h_nn1 : 0 ≤ (n : ℝ) * p n := mul_nonneg (Nat.cast_nonneg n) measureReal_nonneg
            have h_nn2 : 0 ≤ ∫ z in Set.Ioi (threshold a b n x), z ^ 2 ∂μ :=
              setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ sq_nonneg _
            have h1_lt : |t| * δ * ((n : ℝ) * p n) ≤ (|t| + 1) * δ * B := by gcongr; linarith
            have h2_lt : |t| * δ⁻¹ * (∫ z in Set.Ioi (threshold a b n x), z ^ 2 ∂μ) ≤
                (|t| + 1) * δ⁻¹ * (ε * δ / (3 * (|t| + 1))) := by gcongr; linarith
            have hsum_eq : (|t| + 1) * δ * B + (|t| + 1) * δ⁻¹ * (ε * δ / (3 * (|t| + 1))) =
                2 * ε / 3 := by
              dsimp only [δ]; field_simp [hB_pos.ne', (show |t| + 1 ≠ 0 by positivity)]; ring
            calc (n : ℝ) * ‖I1 n - (p n : ℂ)‖
                ≤ (n : ℝ) * ((|t| / Real.sqrt (n : ℝ)) *
                    (M * p n + M⁻¹ * ∫ z in Set.Ioi (threshold a b n x), z ^ 2 ∂μ)) :=
                  mul_le_mul_of_nonneg_left hnorm_le (Nat.cast_nonneg n)
              _ = |t| * δ * ((n : ℝ) * p n) +
                    |t| * δ⁻¹ * (∫ z in Set.Ioi (threshold a b n x), z ^ 2 ∂μ) := by
                  dsimp only [M]; field_simp [hsn_pos.ne', hδ_pos.ne']; rw [sq, hsq_n]; ring
              _ ≤ (|t| + 1) * δ * B + (|t| + 1) * δ⁻¹ * (ε * δ / (3 * (|t| + 1))) :=
                  add_le_add h1_lt h2_lt
              _ < ε := by linarith
          have hdom_total := (hnp.mul hI0_zero).add hI1_zero; rw [mul_zero, add_zero] at hdom_total
          refine squeeze_zero (fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) (fun n ↦ ?_)
            hdom_total
          rw [h_alg n]
          have hcdf_abs : ‖(cdf μ (threshold a b n x) : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg μ _)]
            exact cdf_le_one μ _
          calc (n : ℝ) * ‖(p n : ℂ) * (ψ n - (cdf μ (threshold a b n x) : ℂ)) -
                (cdf μ (threshold a b n x) : ℂ) * (I1 n - (p n : ℂ))‖
              ≤ (n : ℝ) * (p n * ‖ψ n - (cdf μ (threshold a b n x) : ℂ)‖ +
                  1 * ‖I1 n - (p n : ℂ)‖) := by
                refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (Nat.cast_nonneg n)
                rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_nonneg measureReal_nonneg]; gcongr
            _ = ((n : ℝ) * p n) * ‖ψ n - (cdf μ (threshold a b n x) : ℂ)‖ +
                  (n : ℝ) * ‖I1 n - (p n : ℂ)‖ := by ring
        have hdom_rat := h_num_diff.const_mul 2; rw [mul_zero] at hdom_rat
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom_rat
          (Eventually.of_forall fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) ?_
        filter_upwards
          [hden_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hden
        have hden_ne : (cdf μ (threshold a b n x) : ℂ) * charFun μ (t / Real.sqrt (n : ℝ)) ≠ 0 := by
          intro h0; rw [h0, norm_zero] at hden; linarith
        change (n : ℝ) * ‖ψ n / ((cdf μ (threshold a b n x) : ℂ) *
            charFun μ (t / Real.sqrt (n : ℝ))) - 1‖ ≤ _
        rw [div_sub_one hden_ne, norm_div]
        calc (n : ℝ) * (‖ψ n - (cdf μ (threshold a b n x) : ℂ) *
              charFun μ (t / Real.sqrt (n : ℝ))‖ /
            ‖(cdf μ (threshold a b n x) : ℂ) * charFun μ (t / Real.sqrt (n : ℝ))‖)
            ≤ (n : ℝ) * (‖ψ n - (cdf μ (threshold a b n x) : ℂ) *
                charFun μ (t / Real.sqrt (n : ℝ))‖ / (1 / 2)) := by gcongr
          _ = 2 * ((n : ℝ) * ‖ψ n - (cdf μ (threshold a b n x) : ℂ) *
                charFun μ (t / Real.sqrt (n : ℝ))‖) := by ring
      have h_char_prod := h_std_char.mul h_ratio_pow; rw [mul_one] at h_char_prod
      refine h_char_prod.congr' ?_
      filter_upwards [eventually_ge_atTop (max N_A 1),
        hA_lim.eventually (Ioi_mem_nhds (half_lt_self hprod_pos)),
        hden_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn hPA_pos hden
      have hn1 : 1 ≤ n := (le_max_right N_A 1).trans hn
      have hPA_pos' : 0 < P.real (A n) := lt_trans (half_pos hprod_pos) hPA_pos
      have hden_ne : (cdf μ (threshold a b n x) : ℂ) * charFun μ (t / Real.sqrt (n : ℝ)) ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hden; linarith
      have hcdf_ne : (cdf μ (threshold a b n x) : ℂ) ≠ 0 := left_ne_zero_of_mul hden_ne
      have hcf_ne : charFun μ (t / Real.sqrt (n : ℝ)) ≠ 0 := right_ne_zero_of_mul hden_ne
      have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      rw [hν_eq n hPA_pos']
      conv_rhs => rw [charFun_apply_real, integral_map (hS_meas n).aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop)),
        integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hPA_pos'.le,
        Complex.real_smul, ← integral_indicator (hA_meas n)]
      let f_n : ℕ → ℝ → ℂ := fun i z ↦
        if i ∈ J n then
          (Set.Iic (threshold a b n x)).indicator (fun _ ↦ (1 : ℂ)) z *
            Complex.exp (Complex.I * ↑(t / Real.sqrt (n : ℝ)) * ↑z)
        else Complex.exp (Complex.I * ↑(t / Real.sqrt (n : ℝ)) * ↑z)
      have hf_meas : ∀ i : ℕ, Measurable (f_n i) := fun i ↦ by
        dsimp only [f_n]; split_ifs
        · exact (measurable_const.indicator measurableSet_Iic).mul (by fun_prop)
        · fun_prop
      have h_integrand : ∀ ω : Ω,
          (A n).indicator (fun ω ↦ Complex.exp (↑t * ↑(S_norm n ω) * Complex.I)) ω =
            ∏ i ∈ Finset.range n, (f_n i ∘ X i) ω := fun ω ↦ by
        have hexp_prod : Complex.exp (↑t * ↑(S_norm n ω) * Complex.I) =
            ∏ i ∈ Finset.range n,
              Complex.exp (Complex.I * ↑(t / Real.sqrt (n : ℝ)) * ↑(X i ω)) := by
          dsimp only [S_norm, partialSum_def]; rw [← Complex.exp_sum]; congr 1; push_cast
          simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        dsimp only [f_n, Function.comp_apply]
        rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hJ_sub n),
          Finset.prod_mul_distrib, mul_assoc, mul_comm (∏ i ∈ J n, Complex.exp _),
          ← Finset.sdiff_eq_filter, Finset.prod_sdiff (hJ_sub n), ← hexp_prod]
        by_cases hω : ω ∈ A n
        · rw [Set.indicator_of_mem hω,
            Finset.prod_eq_one fun i hi ↦ Set.indicator_of_mem
              (show X i ω ∈ Set.Iic (threshold a b n x) from hω i hi) _, one_mul]
        · rw [Set.indicator_of_notMem hω]; dsimp only [A, Set.mem_ofPred_eq] at hω; push Not at hω
          obtain ⟨i, hi, hgt⟩ := hω
          rw [Finset.prod_eq_zero hi (Set.indicator_of_notMem
            (show X i ω ∉ Set.Iic (threshold a b n x) from not_le.mpr hgt) _), zero_mul]
      simp_rw [h_integrand]
      rw [integral_finset_prod_of_iIndepFun (h.indep.comp f_n hf_meas)
        (fun i ↦ (hf_meas i).comp (h.measurable i)) (Finset.range n)]
      dsimp only [f_n, Function.comp_apply]
      have h_int_ite : ∀ i : ℕ, (∫ ω, (if i ∈ J n then
            (Set.Iic (threshold a b n x)).indicator (fun _ ↦ (1 : ℂ)) (X i ω) *
              Complex.exp (Complex.I * ↑(t / Real.sqrt (n : ℝ)) * ↑(X i ω))
          else Complex.exp (Complex.I * ↑(t / Real.sqrt (n : ℝ)) * ↑(X i ω))) ∂P) =
          if i ∈ J n then
            (∫ ω, (Set.Iic (threshold a b n x)).indicator (fun _ ↦ (1 : ℂ)) (X i ω) *
              Complex.exp (Complex.I * ↑(t / Real.sqrt (n : ℝ)) * ↑(X i ω)) ∂P)
          else (∫ ω, Complex.exp (Complex.I * ↑(t / Real.sqrt (n : ℝ)) * ↑(X i ω)) ∂P) := fun i ↦ by
        by_cases hi : i ∈ J n <;> simp [hi]
      simp_rw [h_int_ite]
      rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hJ_sub n)]
      let φ_J : ℝ → ℂ := fun z ↦
        (Set.Iic (threshold a b n x)).indicator (fun _ ↦ (1 : ℂ)) z *
          Complex.exp (Complex.I * ↑(t / Real.sqrt (n : ℝ)) * ↑z)
      have hfac_J : ∀ i ∈ J n,
          (∫ ω, (Set.Iic (threshold a b n x)).indicator (fun _ ↦ (1 : ℂ)) (X i ω) *
            Complex.exp (Complex.I * ↑(t / Real.sqrt (n : ℝ)) * ↑(X i ω)) ∂P) = ψ n := fun i _ ↦ by
        change ∫ ω, φ_J (X i ω) ∂P = ψ n
        have hφ_meas : AEStronglyMeasurable φ_J (Measure.map (X i) P) := by
          dsimp only [φ_J]
          exact ((measurable_const.indicator measurableSet_Iic).mul
            (by fun_prop)).aestronglyMeasurable
        rw [← integral_map (h.measurable i).aemeasurable hφ_meas, (h.hasLaw i).map_eq]
        dsimp only [φ_J, ψ]
        rw [← integral_indicator measurableSet_Iic]
        exact integral_congr_ae (ae_of_all _ fun z ↦ by
          by_cases hz : z ∈ Set.Iic (threshold a b n x) <;> simp [hz])
      let φ_Jc : ℝ → ℂ := fun z ↦ Complex.exp (Complex.I * ↑(t / Real.sqrt (n : ℝ)) * ↑z)
      have hfac_Jc : ∀ i ∈ (Finset.range n).filter (fun i ↦ i ∉ J n),
          (∫ ω, Complex.exp (Complex.I * ↑(t / Real.sqrt (n : ℝ)) * ↑(X i ω)) ∂P) =
            charFun μ (t / Real.sqrt (n : ℝ)) := fun i _ ↦ by
        change ∫ ω, φ_Jc (X i ω) ∂P = charFun μ (t / Real.sqrt (n : ℝ))
        rw [← integral_map (h.measurable i).aemeasurable
          (Continuous.aestronglyMeasurable (by fun_prop)), (h.hasLaw i).map_eq, charFun_apply_real]
        exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only [φ_Jc]; congr 1; ring)
      have hcard_Jc : ((Finset.range n).filter (fun i ↦ i ∉ J n)).card = n - (J n).card := by
        rw [← Finset.sdiff_eq_filter, Finset.card_sdiff, Finset.inter_eq_left.mpr (hJ_sub n),
          Finset.card_range]
      rw [Finset.prod_congr rfl hfac_J, Finset.prod_const,
        Finset.prod_congr rfl hfac_Jc, Finset.prod_const, hcard_Jc, hA_prob n]
      have hcard_le : (J n).card ≤ n :=
        (Finset.card_le_card (hJ_sub n)).trans_eq (Finset.card_range n)
      have hsplit_pow : (charFun μ (t / Real.sqrt (n : ℝ))) ^ n =
          (charFun μ (t / Real.sqrt (n : ℝ))) ^ (J n).card *
            (charFun μ (t / Real.sqrt (n : ℝ))) ^ (n - (J n).card) := by
        rw [← pow_add, Nat.add_sub_of_le hcard_le]
      dsimp only [ratio]
      rw [hsplit_pow, div_pow, mul_pow]; push_cast
      field_simp [pow_ne_zero _ hcdf_ne, pow_ne_zero _ hcf_ne]
    let ν_pm : ℕ → ProbabilityMeasure ℝ := fun n ↦ ⟨ν n, hν_prob n⟩
    let μ₀ : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
    have hns_μ₀ : NullSingletonClass (μ₀ : Measure ℝ) :=
      ⟨fun z ↦ (nullSingletonClass_gaussianReal (one_ne_zero : (1 : ℝ≥0) ≠ 0)).measure_singleton z⟩
    have hν_tendsto : Tendsto ν_pm atTop (𝓝 μ₀) :=
      ProbabilityMeasure.tendsto_of_tendsto_charFun hν_char
    have h_cdf_lim : Tendsto (fun n : ℕ ↦ cdf (ν n) y) atTop
        (𝓝 (cdf (gaussianReal 0 1) y)) := by
      have hkol := @ProbabilityMeasure.tendsto_kolmogorovCdfDist_of_tendsto
        ℕ atTop ν_pm μ₀ hns_μ₀ hν_tendsto
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ (Real.norm_eq_abs _).trans_le (abs_sub_le_kolmogorovCdfDist
          (bddAbove_range_abs_cdf_sub _ _) y)) hkol)
    refine (hA_lim.mul h_cdf_lim).congr' ?_
    filter_upwards [h_ev_eq,
      hA_lim.eventually (Ioi_mem_nhds (half_lt_self hprod_pos))] with n hev hPA_pos
    have hPA_pos' : 0 < P.real (A n) := lt_trans (half_pos hprod_pos) hPA_pos
    rw [hev, cdf_eq_real, hν_eq n hPA_pos', Measure.real_def, Measure.real_def,
      Measure.map_apply (hS_meas n) measurableSet_Iic,
      show S_norm n ⁻¹' Set.Iic y = B n from rfl,
      smul_apply, Measure.restrict_apply (hB_meas n), smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal ENNReal.toReal_nonneg,
      ← Measure.real_def, Set.inter_comm (A n), mul_inv_cancel_left₀ hPA_pos'.ne', Measure.real_def]


end Papers.arxiv_2312_09499
