module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Lando, Sirio Legramanti,
   "Bootstrap-based tests for the total time on test and the excess wealth orders",
   arXiv:2310.13339, https://arxiv.org/abs/2310.13339, DOI:
   https://doi.org/10.1016/j.jspi.2025.106315. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13339.Defs
public import Papers.arxiv_2310_13339.TransformsAndOrders

import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Quantile

/-!
# Empirical TTT Algebra, Barlow–van Zwet Uniform Consistency, and Test Divergence

Formalizes empirical TTT algebra (Section 2.1 L262–265, Section 6 L381), Barlow–van Zwet uniform
strong consistency and convergence in probability, Assumption 1 compatibility, and the Lemma 1
Part 2, NBUE, and excess wealth divergence theorems (L299, L338, L363).
-/

public section

namespace Papers.arxiv_2310_13339

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped unitInterval ENNReal Topology

/-! ### Empirical TTT algebra (Section 2.1 L262–265 & Section 6 L381) -/

/-- Order-statistic representation of `empTttGrid x k` for `1 ≤ k ≤ n` (L263). -/
theorem empTttGrid_eq_sum_Icc_ithOrderStat {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (x : Fin n → ℝ) : empTttGrid x k = ((∑ i ∈ Finset.Icc 1 k, ithOrderStat i x) +
      ((n - k : ℕ) : ℝ) * ithOrderStat k x) / (n : ℝ) := by
  rw [empTttGrid_of_le hk1 hkn, totalTimeOnTest_eq_sum_Icc_ithOrderStat hk1 hkn]

/-- Normalized-spacing representation of `empTttGrid x k` for `1 ≤ k ≤ n` (L263). -/
theorem empTttGrid_eq_sum_orderStatSpacings {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (x : Fin n → ℝ) : empTttGrid x k = ((1 : ℝ) / (n : ℝ)) *
      ∑ i : Fin k, ((n - i.1 : ℕ) : ℝ) * orderStatSpacings x ⟨i.1, by omega⟩ := by
  rw [empTttGrid_of_le hk1 hkn, totalTimeOnTest_eq_sum_orderStatSpacings hk1 hkn]; ring

theorem empTttTransform_zero {n : ℕ} (x : Fin n → ℝ) : empTttTransform x 0 = 0 := by
  by_cases hn : n = 0 <;> simp [empTttTransform_apply, empTttReal_def, hn]

/-- Endpoint value `T_{F_n}(1) = (∑ i, x i) / n` (L265). -/
theorem empTttTransform_one_eq_sampleMean {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    empTttTransform x 1 = (∑ i : Fin n, x i) / (n : ℝ) := by
  rw [empTttTransform_apply, empTttReal_def]
  simp [show n ≠ 0 by omega, zero_lt_one.not_ge, empTttGrid_self hn x]

/-- Grid evaluation of `empTttReal` at `k / n` for `k ≤ n` (`1 ≤ n`). -/
theorem empTttReal_nat_div {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) (x : Fin n → ℝ) :
    empTttReal x ((k : ℝ) / (n : ℝ)) = empTttGrid x k := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos; · simp [empTttReal_def, show n ≠ 0 by omega]
  rcases hk.lt_or_eq with hkn | hkn
  · simp [empTttReal_def, show n ≠ 0 by omega, not_le.mpr (div_pos (Nat.cast_pos.mpr hk_pos)
      hn_pos), not_le.mpr ((div_lt_one hn_pos).mpr (Nat.cast_lt.mpr hkn)),
      mul_div_cancel₀ _ hn_pos.ne']
  · rw [hkn, div_self hn_pos.ne', empTttReal_def]; simp [show n ≠ 0 by omega, zero_lt_one.not_ge]

/-- Grid evaluation of `empTttTransform` at `k / n ∈ [0, 1]` for `k ≤ n` (`1 ≤ n`). -/
theorem empTttTransform_nat_div {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) (x : Fin n → ℝ) :
    empTttTransform x ⟨(k : ℝ) / (n : ℝ), ⟨div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n),
      div_le_one_of_le₀ (by exact_mod_cast hk) (Nat.cast_nonneg n)⟩⟩ = empTttGrid x k :=
  (empTttTransform_apply x _).trans (empTttReal_nat_div hn hk x)

private lemma orderStatSpacings_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (i : Fin n) :
    0 ≤ orderStatSpacings x i := by
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hi_pos
  · have : NeZero n := ⟨by omega⟩; rw [show i = 0 from Fin.ext hi0, orderStatSpacings_zero,
      TauCeti.orderStatistic_def]; exact hx _
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [show i = (⟨i.1 - 1, by omega⟩ : Fin m).succ from Fin.ext (by dsimp; omega),
      orderStatSpacings_succ, TauCeti.orderStatistic_def, TauCeti.orderStatistic_def, sub_nonneg]
    exact Tuple.monotone_sort x (Fin.castSucc_le_succ _)

/-- Monotonicity of `empTttGrid x` when `∀ i, 0 ≤ x i`. -/
theorem empTttGrid_mono {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    Monotone (empTttGrid x) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  by_cases hn : n = 0; · subst hn; cases k <;> simp [empTttGrid_def, totalTimeOnTest_def]
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [empTttGrid_zero, empTttGrid_eq_sum_orderStatSpacings (k := 1) le_rfl (by omega) x]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (Nat.cast_nonneg _) (orderStatSpacings_nonneg hx _))
  · by_cases hkn : k + 1 ≤ n
    · rw [empTttGrid_eq_sum_orderStatSpacings hk0 (by omega) x,
        empTttGrid_eq_sum_orderStatSpacings (by omega) hkn x, Fin.sum_univ_castSucc]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (mul_nonneg (Nat.cast_nonneg _) (orderStatSpacings_nonneg hx _))) (by positivity)
    · by_cases hkn2 : k = n; · subst hkn2; simp [empTttGrid_def, hn]
      · simp [empTttGrid_def, hk0.ne', show n < k by omega, show n < k + 1 by omega]

private lemma empTttReal_interp_mem_Icc {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) {u : ℝ}
    (hu0 : 0 ≤ u) : let k := ⌊(n : ℝ) * u⌋₊; let t := (n : ℝ) * u - k
    empTttGrid x k ≤ (1 - t) * empTttGrid x k + t * empTttGrid x (k + 1) ∧
      (1 - t) * empTttGrid x k + t * empTttGrid x (k + 1) ≤ empTttGrid x (k + 1) := by
  have h1 := sub_nonneg.mpr (Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) hu0))
  have h2 := sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one ((n : ℝ) * u)).le
  have := empTttGrid_mono hx (Nat.le_add_right ⌊(n : ℝ) * u⌋₊ 1)
  exact ⟨by nlinarith, by nlinarith⟩

private lemma empTttReal_bounds {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (p : ℝ) :
    0 ≤ empTttReal x p ∧ empTttReal x p ≤ empTttGrid x n := by
  have hg0 : ∀ k, 0 ≤ empTttGrid x k :=
    fun k ↦ (empTttGrid_zero x).symm.trans_le (empTttGrid_mono hx (Nat.zero_le k))
  have hle : ∀ k, empTttGrid x k ≤ empTttGrid x n := fun k ↦ by
    rcases le_or_gt k n with h | h; · exact empTttGrid_mono hx h
    by_cases hn0 : n = 0 <;> simp [empTttGrid_def, totalTimeOnTest_def, hn0,
      show k ≠ 0 by omega, h]
  rw [empTttReal_def]; split_ifs with hn hp0 hp1
  · simp [empTttGrid_def, hn]
  · exact ⟨le_rfl, hg0 n⟩
  · exact ⟨hg0 n, le_rfl⟩
  · have h := empTttReal_interp_mem_Icc hx (not_le.mp hp0).le (n := n)
    exact ⟨(hg0 _).trans h.1, h.2.trans (hle _)⟩

/-- Monotonicity of `empTttReal x` on `ℝ` when `∀ i, 0 ≤ x i`. -/
theorem monotone_empTttReal {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    Monotone (empTttReal x) := by
  intro p q hpq; by_cases hn : n = 0; · subst hn; simp [empTttReal_def]
  rcases le_or_gt p 0 with hp0 | hp0
  · conv_lhs => rw [empTttReal_def]; simp only [hn, hp0, ↓reduceIte]
    exact (empTttReal_bounds hx q).1
  rcases le_or_gt 1 q with hq1 | hq1
  · conv_rhs =>
      rw [empTttReal_def]; simp only [hn, not_le.mpr (hp0.trans_le hpq), hq1, ↓reduceIte]
    exact (empTttReal_bounds hx p).2
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [empTttReal_def, empTttReal_def]; simp only [hn, not_le.mpr hp0,
    not_le.mpr (hpq.trans_lt hq1), not_le.mpr (hp0.trans_le hpq), not_le.mpr hq1, ↓reduceIte]
  have h1 := empTttReal_interp_mem_Icc hx hp0.le (n := n)
  have h2 := empTttReal_interp_mem_Icc hx (hp0.trans_le hpq).le (n := n)
  rcases eq_or_lt_of_le (Nat.floor_mono (mul_le_mul_of_nonneg_left hpq hn0.le)) with he | hlt
  · have hstep := empTttGrid_mono hx (Nat.le_add_right ⌊(n : ℝ) * p⌋₊ 1)
    have hmul := mul_le_mul_of_nonneg_left hpq hn0.le
    dsimp only at h1 h2; rw [← he] at h2 ⊢; nlinarith [h1, h2, hstep, hmul]
  · exact h1.2.trans ((empTttGrid_mono hx hlt).trans h2.1)

/-- Monotonicity of `empTttTransform x` on `I` when `∀ i, 0 ≤ x i`. -/
theorem empTttTransform_mono {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    Monotone (empTttTransform x) := fun _ _ hpq ↦ by
  rw [empTttTransform_apply, empTttTransform_apply]; exact monotone_empTttReal hx hpq

/-- `empTttTransform x` is monotone on `Set.univ : Set I` when `∀ i, 0 ≤ x i`. -/
theorem empTttTransform_monoOn {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    MonotoneOn (empTttTransform x) Set.univ := (empTttTransform_mono hx).monotoneOn _

/-- For `1 ≤ k ≤ n` and `∀ i, 0 ≤ x i`, `empTttGrid x k` equals `rmst Phat_x (X_{(k)})` (L262). -/
theorem empTttGrid_eq_rmst_empiricalMeasure {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    empTttGrid x k = rmst (empiricalMeasureOfFintype x : Measure ℝ) (ithOrderStat k x) := by
  have hP0 : (empiricalMeasureOfFintype x : Measure ℝ) (Set.Iio 0) = 0 := by
    rw [empiricalMeasureOfFintype_apply measurableSet_Iio]; simp [(hx _).not_gt]
  rw [rmst_eq_integral_min hP0 (by rw [ithOrderStat_of_mem hk1 hkn,
      TauCeti.orderStatistic_def]; exact hx _), integral_empiricalMeasureOfFintype (by fun_prop),
    Fintype.card_fin, smul_eq_mul, inv_mul_eq_div, empTttGrid_of_le hk1 hkn,
    totalTimeOnTest_of_mem hk1 hkn, ithOrderStat_of_mem hk1 hkn]
  congr 1; rw [← Equiv.sum_comp (Tuple.sort x)
      fun i : Fin n ↦ min (x i) (TauCeti.orderStatistic ⟨k - 1, by omega⟩ x),
    ← Equiv.sum_comp (finCongr (Nat.add_sub_of_le hkn)), Fin.sum_univ_add]; congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [TauCeti.orderStatistic_def]
    exact (min_eq_left (Tuple.monotone_sort x (Fin.mk_le_mk.mpr (by omega)))).symm
  · conv_lhs =>
      rw [← nsmul_eq_mul, ← Fintype.card_fin (n - k), ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; simp only [TauCeti.orderStatistic_def]
    exact (min_eq_right
      (Tuple.monotone_sort x (Fin.mk_le_mk.mpr (by dsimp [finCongr]; omega)))).symm

/-- Exact step-function quantile of `empiricalMeasureOfFintype x` on `((k - 1)/n, k/n]`. -/
theorem quantile_empiricalMeasureOfFintype_eq_ithOrderStat {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k)
    (hkn : k ≤ n) (x : Fin n → ℝ) {p : ℝ} (hp_lo : ((k : ℝ) - 1) / (n : ℝ) < p)
    (hp_hi : p ≤ (k : ℝ) / (n : ℝ)) :
    (empiricalMeasureOfFintype x : Measure ℝ).quantile p = ithOrderStat k x := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [Measure.quantile_def, show {y : ℝ | p ≤ cdf (empiricalMeasureOfFintype x : Measure ℝ) y} =
      Set.Ici (ithOrderStat k x) from by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_Ici, ← empiricalCdfOfFintype_def,
      empiricalCdfOfFintype_apply, Fintype.card_fin]
    rw [show (∑ i : Fin n, (Set.Iic y).indicator (1 : ℝ → ℝ) (x i)) =
        ((Finset.univ.filter fun i : Fin n ↦ x i ≤ y).card : ℝ) from by
          simp [Set.indicator_apply], inv_mul_eq_div, le_div_iff₀ hn0]
    have := (div_lt_iff₀ hn0).mp hp_lo; have hhi := (le_div_iff₀ hn0).mp hp_hi
    rw [show p * n ≤ ((Finset.univ.filter fun i : Fin n ↦ x i ≤ y).card : ℝ) ↔
        k - 1 < (Finset.univ.filter fun i : Fin n ↦ x i ≤ y).card from
      ⟨fun h ↦ Nat.cast_lt (α := ℝ).mp (by rw [Nat.cast_sub hk1, Nat.cast_one]; linarith),
        fun h ↦ hhi.trans (Nat.cast_le.mpr (by omega))⟩,
      ithOrderStat_of_mem hk1 hkn, TauCeti.orderStatistic_le_iff], csInf_Ici]

/-- Difference between `empTttTransform` and `rmst Phat_x (Phat_x⁻¹(p))` on `((k - 1)/n, k/n]`
is bounded by `empTttGrid x k - empTttGrid x (k - 1)` (Section 6, line 381). -/
theorem empTttTransform_sub_step_le {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) {p : I}
    (hp_lo : ((k : ℝ) - 1) / (n : ℝ) < (p : ℝ)) (hp_hi : (p : ℝ) ≤ (k : ℝ) / (n : ℝ)) :
    |empTttTransform x p - rmst (empiricalMeasureOfFintype x : Measure ℝ)
        ((empiricalMeasureOfFintype x : Measure ℝ).quantile (p : ℝ))| ≤
      empTttGrid x k - empTttGrid x (k - 1) := by
  have hn1 : 1 ≤ n := hk1.trans hkn
  rw [quantile_empiricalMeasureOfFintype_eq_ithOrderStat hk1 hkn x hp_lo hp_hi,
    ← empTttGrid_eq_rmst_empiricalMeasure hk1 hkn hx]
  have h1 : empTttGrid x (k - 1) ≤ empTttTransform x p :=
    (empTttTransform_nat_div hn1 ((Nat.sub_le k 1).trans hkn) x).symm.trans_le
      (empTttTransform_mono hx (Subtype.coe_le_coe.mpr (by
        change ((k - 1 : ℕ) : ℝ) / n ≤ (p : ℝ); rw [Nat.cast_sub hk1, Nat.cast_one]
        exact hp_lo.le)))
  have h2 : empTttTransform x p ≤ empTttGrid x k :=
    (empTttTransform_mono hx hp_hi).trans_eq (empTttTransform_nat_div hn1 hkn x)
  rw [abs_of_nonpos (sub_nonpos.mpr h2), neg_sub]; linarith

/-! ### Deterministic core & Barlow–van Zwet uniform consistency (L265, L351) -/

private lemma abs_rmst_sub_rmst_le (P Q : Measure ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    |rmst P τ - rmst Q τ| ≤ τ * kolmogorovSmirnovDist P Q := by
  have hi := (integrableOn_survivalFun_Ioc P 0 τ).sub (integrableOn_survivalFun_Ioc Q 0 τ)
  rw [rmst_def, rmst_def, ← integral_sub (integrableOn_survivalFun_Ioc P 0 τ)
    (integrableOn_survivalFun_Ioc Q 0 τ)]
  refine (Real.norm_eq_abs _).symm.trans_le ((norm_integral_le_integral_norm _).trans
    ((setIntegral_mono_on hi.norm (integrableOn_const (C := kolmogorovSmirnovDist P Q)
      (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun t _ ↦ by
        simpa [Real.norm_eq_abs, survivalFun_def, sub_sub_sub_cancel_left, abs_sub_comm] using
          abs_cdf_sub_le_kolmogorovSmirnovDist P Q t).trans_eq
      (by rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hτ, sub_zero])))

private lemma exists_delta_nat_abs_empTttTransform_sub_lt_at {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h0 : μ (Set.Iio 0) = 0)
    (hcont : ContinuousOn (tttTransform μ) (Set.Icc 0 1))
    {p ε : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) :
    ∃ δ > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (n : ℕ), N₀ ≤ n → ∀ [NeZero n] (x : Fin n → ℝ),
      (∀ i, 0 ≤ x i) → kolmogorovSmirnovDist (empiricalMeasureOfFintype x : Measure ℝ) μ < δ →
      |empTttTransform x ⟨p, ⟨hp.1.le, hp.2.le⟩⟩ - tttTransform μ p| < ε := by
  obtain ⟨r, hr, hr_ball⟩ :=
    Metric.continuousOn_iff.mp hcont p ⟨hp.1.le, hp.2.le⟩ (ε / 2) (half_pos hε)
  set η : ℝ := min (min (p / 4) ((1 - p) / 4)) (r / 3)
  have hη : 0 < η := lt_min (lt_min (by linarith [hp.1]) (by linarith [hp.2])) (by linarith)
  have hη_p : 2 * η < p := by
    linarith [((min_le_left _ _).trans (min_le_left _ _) : η ≤ p / 4), hp.1]
  have hη_1p : p + 2 * η < 1 := by
    linarith [((min_le_left _ _).trans (min_le_right _ _) : η ≤ (1 - p) / 4), hp.2]
  have hT : ∀ q ∈ Set.Icc (0 : ℝ) 1, |q - p| = 2 * η → |tttTransform μ q - tttTransform μ p| <
      ε / 2 := fun q hq hd ↦ hr_ball q hq
    (by rw [Real.dist_eq, hd]; linarith [(min_le_right _ _ : η ≤ r / 3)])
  have hμ_nn : ∀ᵐ y ∂μ, (0 : ℝ) ≤ y := ae_iff.mpr (by convert h0; simp [not_le])
  set τ_lo := μ.quantile (p - 2 * η); set τ_hi := μ.quantile (p + 2 * η)
  have hτ_lo_nn : 0 ≤ τ_lo :=
    Set.ordConnected_Ici.quantile_mem hμ_nn (sub_pos.mpr hη_p) (by linarith)
  have hτ_hi_nn : 0 ≤ τ_hi := Set.ordConnected_Ici.quantile_mem hμ_nn (by linarith [hp.1]) hη_1p
  obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt hη
  refine ⟨min η (ε / (4 * (τ_hi + 1))), lt_min hη (by positivity), max 2 (N₁ + 1), by omega,
    fun n hn _ x hx hks ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hinv_n : 1 < η * n := (div_lt_iff₀ hn_pos).mp ((one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast le_trans (le_max_right 2 _) hn)).trans_lt hN₁)
  set k : ℕ := Nat.ceil ((n : ℝ) * p)
  have hk1_pos : 1 ≤ k := Nat.ceil_pos.mpr (mul_pos hn_pos hp.1)
  have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1_pos, Nat.cast_one]
  have hk_ge : p ≤ (k : ℝ) / n := (le_div_iff₀ hn_pos).mpr (mul_comm (n : ℝ) p ▸ Nat.le_ceil _)
  have hk_lt_eta : (k : ℝ) / n < p + η := (div_lt_iff₀ hn_pos).mpr (by
    linarith [Nat.ceil_lt_add_one (mul_nonneg hn_pos.le hp.1.le),
      show (p + η) * n = n * p + η * n by ring])
  have hk_lt_n : k < n := Nat.cast_lt (α := ℝ).mp ((div_lt_one hn_pos).mp (by linarith))
  have hk1_gt_eta : p - η < ((k - 1 : ℕ) : ℝ) / n := (lt_div_iff₀ hn_pos).mpr (by
    rw [hk_cast]; linarith [Nat.le_ceil ((n : ℝ) * p), show (p - η) * n = n * p - η * n by ring])
  have hk1_ge1 : 1 ≤ k - 1 :=
    Nat.pos_of_ne_zero fun h0' ↦ by simp [h0'] at hk1_gt_eta; linarith
  have hk1_le : ((k - 1 : ℕ) : ℝ) / n ≤ p := (div_le_iff₀ hn_pos).mpr (by
    rw [hk_cast]; linarith [Nat.ceil_lt_add_one (mul_nonneg hn_pos.le hp.1.le)])
  let Phat : Measure ℝ := (empiricalMeasureOfFintype x : Measure ℝ)
  have hksη : kolmogorovSmirnovDist Phat μ < η := hks.trans_le (min_le_left _ _)
  have hks_hi : τ_hi * kolmogorovSmirnovDist Phat μ < ε / 4 :=
    (mul_le_mul_of_nonneg_left (hks.le.trans (min_le_right _ _)) hτ_hi_nn).trans_lt
      ((mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)).trans_eq
        (by field_simp [(show 0 < τ_hi + 1 by positivity).ne']))
  have hks_lo : τ_lo * kolmogorovSmirnovDist Phat μ < ε / 4 := (mul_le_mul_of_nonneg_right
    (Measure.monotoneOn_quantile μ ⟨by linarith, by linarith⟩ ⟨by linarith [hp.1], hη_1p⟩
      (by linarith)) (kolmogorovSmirnovDist_nonneg _ _)).trans_lt hks_hi
  have hq_hi : Phat.quantile ((k : ℝ) / n) ≤ τ_hi := (Measure.quantile_le_iff Phat (by positivity)
    (by linarith)).mpr (by
      have := (abs_le.mp ((abs_cdf_sub_le_kolmogorovSmirnovDist Phat μ τ_hi).trans hksη.le)).1
      linarith [Measure.le_cdf_quantile μ hη_1p])
  have hq_lo : τ_lo ≤ Phat.quantile (((k - 1 : ℕ) : ℝ) / n) := le_of_forall_lt_imp_le_of_dense
    fun y hy ↦ ((Measure.lt_quantile_iff Phat (by linarith) (hk1_le.trans_lt hp.2)).mpr (by
      have := (Measure.lt_quantile_iff μ (sub_pos.mpr hη_p) (by linarith)).mp hy
      linarith
        [(abs_le.mp ((abs_cdf_sub_le_kolmogorovSmirnovDist Phat μ y).trans hksη.le)).2])).le
  have hhi_bound : empTttGrid x k < tttTransform μ p + ε := by
    rw [empTttGrid_eq_rmst_empiricalMeasure hk1_pos hk_lt_n.le hx,
      ← quantile_empiricalMeasureOfFintype_eq_ithOrderStat hk1_pos hk_lt_n.le x
        (div_lt_div_of_pos_right (by linarith) hn_pos) le_rfl]
    linarith [monotone_rmst Phat hq_hi, (abs_lt.mp (hT (p + 2 * η) ⟨by linarith, by linarith⟩
      (by simp [abs_of_pos hη]))).2, tttTransform_of_mem_Ioo μ (by linarith [hp.1] : 0 < p + 2 * η)
      hη_1p, (abs_le.mp (abs_rmst_sub_rmst_le Phat μ hτ_hi_nn)).2]
  have hlo_bound : tttTransform μ p - ε < empTttGrid x (k - 1) := by
    rw [empTttGrid_eq_rmst_empiricalMeasure hk1_ge1 (by omega) hx,
      ← quantile_empiricalMeasureOfFintype_eq_ithOrderStat hk1_ge1 (by omega) x
        (div_lt_div_of_pos_right (by linarith) hn_pos) le_rfl]
    linarith [monotone_rmst Phat hq_lo, (abs_lt.mp (hT (p - 2 * η) ⟨by linarith, by linarith⟩
      (by simp [abs_of_pos hη]))).1, tttTransform_of_mem_Ioo μ (sub_pos.mpr hη_p)
      (by linarith : p - 2 * η < 1), (abs_le.mp (abs_rmst_sub_rmst_le Phat μ hτ_lo_nn)).1]
  have h1 : tttTransform μ p - ε < (empTttTransform x) ⟨p, hp.1.le, hp.2.le⟩ := by
    have hle : empTttGrid x (k - 1) ≤ (empTttTransform x) ⟨p, hp.1.le, hp.2.le⟩ :=
      (empTttTransform_nat_div hn1 (by omega) x).symm.trans_le
        (empTttTransform_mono hx (Subtype.mk_le_mk.mpr hk1_le))
    linarith
  have h2 : (empTttTransform x) ⟨p, hp.1.le, hp.2.le⟩ < tttTransform μ p + ε := by
    have hle : (empTttTransform x) ⟨p, hp.1.le, hp.2.le⟩ ≤ empTttGrid x k :=
      (empTttTransform_mono hx (Subtype.mk_le_mk.mpr hk_ge)).trans_eq
        (empTttTransform_nat_div hn1 hk_lt_n.le x)
    linarith
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Deterministic Barlow–van Zwet core bound: uniform closeness of `empTttTransform x` to
`tttContinuousMap μ` follows from `∀ i, 0 ≤ x i`, small KS/mean error, and large `n`. -/
theorem exists_delta_nat_norm_empTttTransform_sub_lt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ)
    (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Set.Ioo 0 1)) (hpos : ∀ x > 0, 0 < cdf μ x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (n : ℕ), N₀ ≤ n → ∀ [NeZero n] (x : Fin n → ℝ),
      (∀ i, 0 ≤ x i) →
      kolmogorovSmirnovDist (empiricalMeasureOfFintype x : Measure ℝ) μ < δ →
      |(∑ i : Fin n, x i) / (n : ℝ) - ∫ y : ℝ, y ∂μ| < δ →
        ‖empTttTransform x - tttContinuousMap h0 hint hmono hpos‖ < ε := by
  have hcont := continuousOn_tttTransform h0 hint hmono hpos
  obtain ⟨r, hr, hr_ball⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hcont) (ε / 3) (by positivity)
  obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt hr
  set M : ℕ := max 2 (M₀ + 1)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have h1M_lt : 1 / (M : ℝ) < r :=
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast le_max_right 2 _)).trans_lt hM₀
  choose δj hδj_pos Nj _ hNj using fun j : Fin (M - 1) ↦
    exists_delta_nat_abs_empTttTransform_sub_lt_at h0 hcont (p := ((j.1 + 1 : ℕ) : ℝ) / M)
      ⟨div_pos (by positivity) hM_pos, (div_lt_one hM_pos).mpr (Nat.cast_lt.mpr (by omega))⟩
      (by positivity : 0 < ε / 3)
  have hne : (Finset.univ : Finset (Fin (M - 1))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  set δ : ℝ := min (ε / 3) ((Finset.univ : Finset (Fin (M - 1))).inf' hne δj)
  refine ⟨δ, lt_min (by positivity) ((Finset.lt_inf'_iff _).mpr fun j _ ↦ hδj_pos j),
    max 1 ((Finset.univ : Finset (Fin (M - 1))).sup Nj), le_max_left _ _,
    fun n hn _ x hx hks hmean ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left 1 _) hn
  let q (k : ℕ) (hk : k ≤ M) : I :=
    ⟨(k : ℝ) / M, ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hk) hM_pos.le⟩⟩
  have hgrid_err : ∀ k (hk : k ≤ M), |empTttTransform x (q k hk) - tttTransform μ (q k hk)| <
      ε / 3 := fun k hk ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hq0 : q 0 hk = 0 := Subtype.ext (by simp [q])
      rw [hq0, empTttTransform_zero, show ((0 : I) : ℝ) = 0 from rfl, tttTransform_zero,
        sub_self, abs_zero]; positivity
    · by_cases hkM : k = M
      · have hq1 : q k hk = 1 := Subtype.ext (by simp [q, hkM, hM_pos.ne'])
        rw [hq1, empTttTransform_one_eq_sampleMean hn1]
        simpa [tttTransform_one] using hmean.trans_le (min_le_left _ _)
      · have hjk : (⟨k - 1, by omega⟩ : Fin (M - 1)).1 + 1 = k := by dsimp only; omega
        simpa only [q, hjk] using hNj ⟨k - 1, by omega⟩ n
          (le_trans (Finset.le_sup (Finset.mem_univ _)) (le_trans (le_max_right 1 _) hn)) x hx
          (hks.trans_le ((min_le_right _ _).trans (Finset.inf'_le δj (Finset.mem_univ _))))
  refine (ContinuousMap.norm_lt_iff _ hε).mpr fun p ↦ ?_
  rw [ContinuousMap.sub_apply, tttContinuousMap_apply, Real.norm_eq_abs]
  let j : ℕ := min (M - 1) ⌊(M : ℝ) * (p : ℝ)⌋₊; have hj_lt : j < M := by omega
  have hj_lo : (j : ℝ) / M ≤ p := (div_le_iff₀ hM_pos).mpr (mul_comm (p : ℝ) M ▸
    (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (mul_nonneg hM_pos.le p.2.1)))
  have hj_hi : (p : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / M := (le_div_iff₀ hM_pos).mpr (by
    rcases le_or_gt (M - 1) ⌊(M : ℝ) * (p : ℝ)⌋₊ with h | h
    · rw [show j + 1 = M by omega, mul_comm]; exact mul_le_of_le_one_right hM_pos.le p.2.2
    · rw [show j = ⌊(M : ℝ) * (p : ℝ)⌋₊ from min_eq_right h.le, Nat.cast_add, Nat.cast_one,
        mul_comm]; exact (Nat.lt_floor_add_one _).le)
  let q_lo := q j hj_lt.le; let q_hi := q (j + 1) hj_lt
  have hT_gap := abs_lt.mp (hr_ball q_hi q_hi.2 q_lo q_lo.2 (by
    rw [Real.dist_eq, show (q_hi : ℝ) - q_lo = 1 / M by dsimp [q_hi, q_lo, q]; push_cast; ring,
      abs_of_pos (one_div_pos.mpr hM_pos)]; exact h1M_lt))
  have hlo := abs_lt.mp (hgrid_err j hj_lt.le); have hhi := abs_lt.mp (hgrid_err (j + 1) hj_lt)
  exact abs_lt.mpr ⟨by linarith [empTttTransform_mono hx (show q_lo ≤ p from hj_lo),
    tttTransform_monoOn h0 hint p.2 q_hi.2 hj_hi],
    by linarith [empTttTransform_mono hx (show p ≤ q_hi from hj_hi),
    tttTransform_monoOn h0 hint q_lo.2 p.2 hj_lo]⟩

lemma norm_empExcessWealth_sub_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ)
    (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Set.Ioo 0 1)) (hpos : ∀ x > 0, 0 < cdf μ x)
    {n : ℕ} (x : Fin n → ℝ) :
    ‖empExcessWealth x - excessWealthContinuousMap h0 hint hmono hpos‖ ≤
      2 * ‖empTttTransform x - tttContinuousMap h0 hint hmono hpos‖ := by
  let Th := empTttTransform x; let T := tttContinuousMap h0 hint hmono hpos
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun p ↦ ?_
  have h1 := ContinuousMap.norm_coe_le_norm (Th - T) 1
  have hp := ContinuousMap.norm_coe_le_norm (Th - T) p
  rw [ContinuousMap.sub_apply, Real.norm_eq_abs] at h1 hp ⊢
  simp only [empExcessWealth_apply, excessWealthContinuousMap_apply, excessWealth_def,
    ← show T 1 = ∫ y, y ∂μ by simp [T], ← tttContinuousMap_apply h0 hint hmono hpos p]
  exact (show |(Th 1 - Th p) - (T 1 - T p)| = |(Th 1 - T 1) - (Th p - T p)| by ring_nf).trans_le
    ((abs_sub _ _).trans (by linarith))

/-- Tolerance bound for `norm_empScaledTtt_sub_lt`. -/
noncomputable def scaledTttTol (m normT ε : ℝ) : ℝ :=
  min (m / 2) (ε / (2 / m + (2 / m ^ 2) * normT + 1))

lemma norm_empScaledTtt_sub_lt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ)
    (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Set.Ioo 0 1)) (hpos : ∀ x > 0, 0 < cdf μ x)
    (hm : 0 < ∫ x : ℝ, x ∂μ) {n : ℕ} (x : Fin n → ℝ) {ε : ℝ} (_hε : 0 < ε)
    (hnorm : ‖empTttTransform x - tttContinuousMap h0 hint hmono hpos‖ <
      scaledTttTol (∫ y : ℝ, y ∂μ) ‖tttContinuousMap h0 hint hmono hpos‖ ε) :
    ‖empScaledTtt x - scaledTttContinuousMap h0 hint hmono hpos hm‖ < ε := by
  set m : ℝ := ∫ y : ℝ, y ∂μ; let Th := empTttTransform x
  let T := tttContinuousMap h0 hint hmono hpos; set K : ℝ := 2 / m + (2 / m ^ 2) * ‖T‖ + 1
  have hK : 0 < K := by positivity
  have hcm : |Th 1 - m| ≤ ‖Th - T‖ := by
    simpa [T, m, Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (Th - T) 1
  have h1 : |Th 1 - m| < m / 2 := hcm.trans_lt (hnorm.trans_le (min_le_left _ _))
  have hTh1_pos : 0 < Th 1 := lt_trans (half_pos hm) (by linarith [(abs_lt.mp h1).1])
  have hinv_le : (Th 1)⁻¹ ≤ 2 / m := by
    rw [inv_eq_one_div, div_le_div_iff₀ hTh1_pos hm]; linarith [(abs_lt.mp h1).1]
  have hinv_diff : |(Th 1)⁻¹ - m⁻¹| ≤ (2 / m ^ 2) * |Th 1 - m| := by
    rw [inv_sub_inv hTh1_pos.ne' hm.ne', abs_div, abs_of_pos (mul_pos hTh1_pos hm), abs_sub_comm,
      div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos hTh1_pos hm) (sq_pos_of_pos hm)]
    have hm2 : m ^ 2 ≤ 2 * (Th 1 * m) := by nlinarith [(abs_lt.mp h1).1]
    linarith [mul_le_mul_of_nonneg_left hm2 (abs_nonneg (Th 1 - m))]
  rw [show empScaledTtt x - scaledTttContinuousMap h0 hint hmono hpos hm =
      (Th 1)⁻¹ • (Th - T) + ((Th 1)⁻¹ - m⁻¹) • T by
    ext p; simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      smul_eq_mul, empScaledTtt_apply, scaledTttContinuousMap_apply, scaledTttTransform_def,
      div_eq_inv_mul, Th, T, m, tttContinuousMap_apply]; ring]
  refine ((norm_add_le _ _).trans ?_).trans_lt
    ((by nlinarith [norm_nonneg (Th - T), hnorm.trans_le (min_le_right _ _)] :
      (K - 1) * ‖Th - T‖ < K * (ε / K)).trans_eq (mul_div_cancel₀ ε hK.ne'))
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hTh1_pos).le, norm_smul, Real.norm_eq_abs]
  have hle := add_le_add (mul_le_mul_of_nonneg_right hinv_le (norm_nonneg (Th - T)))
    (mul_le_mul_of_nonneg_right hinv_diff (norm_nonneg T))
  have hmul : (2 / m) * ‖Th - T‖ + (2 / m ^ 2 * |Th 1 - m|) * ‖T‖ ≤ (K - 1) * ‖Th - T‖ := by
    dsimp [K]; nlinarith [mul_le_mul_of_nonneg_left hcm (by positivity : 0 ≤ (2 / m ^ 2) * ‖T‖)]
  exact hle.trans hmul

lemma norm_empDelta_sub_le {n m : ℕ} (x : Fin n → ℝ) (y : Fin m → ℝ) (Tμ Tν : C(I, ℝ)) :
    ‖empDelta x y - (Tν - Tμ)‖ ≤ ‖empTttTransform y - Tν‖ + ‖empTttTransform x - Tμ‖ :=
  (by ext p; simp [empDelta_apply]; ring :
    empDelta x y - (Tν - Tμ) = (empTttTransform y - Tν) - (empTttTransform x - Tμ)) ▸
    norm_sub_le _ _

lemma norm_empEwDelta_sub_le {n m : ℕ} (x : Fin n → ℝ) (y : Fin m → ℝ) (Wμ Wν : C(I, ℝ)) :
    ‖empEwDelta x y - (Wν - Wμ)‖ ≤ ‖empExcessWealth y - Wν‖ + ‖empExcessWealth x - Wμ‖ :=
  (by ext p; simp [empEwDelta_apply]; ring :
    empEwDelta x y - (Wν - Wμ) = (empExcessWealth y - Wν) - (empExcessWealth x - Wμ)) ▸
    norm_sub_le _ _

lemma scaledTttTol_pos {m normT ε : ℝ} (hm : 0 < m) (_hT : 0 ≤ normT) (hε : 0 < ε) :
    0 < scaledTttTol m normT ε := lt_min (half_pos hm) (by positivity)

private lemma tendsto_prod_le_add_zero {f g : ℕ → ℝ} {h : ℕ × ℕ → ℝ}
    (hnn : ∀ p, 0 ≤ h p) (hbd : ∀ p, h p ≤ g p.2 + f p.1)
    (hf : Tendsto f atTop (𝓝 0)) (hg : Tendsto g atTop (𝓝 0)) : Tendsto h atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by rw [← Filter.prod_atTop_atTop_eq]; simpa using ((hg.comp tendsto_snd).add
      (hf.comp tendsto_fst))) hnn hbd

/-- **Barlow–van Zwet uniform strong consistency** (`manuscript-TTT_-_REV_-_bw.tex`, L265): for
pairwise independent i.i.d. `(X i)` with law `μ`, `‖T_{F_n} - T_μ‖_∞ → 0` a.s. -/
theorem tendsto_norm_empTttTransform_sub_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ] (h0 : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Set.Ioo 0 1))
    (hpos : ∀ x > 0, 0 < cdf μ x) {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hmap : ∀ i, P.map (X i) = μ) (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ‖empTttTransform (fun i : Fin (n + 1) ↦ X i ω) -
      tttContinuousMap h0 hint hmono hpos‖) atTop (𝓝 0) := by
  have hnonneg : ∀ᵐ ω ∂P, ∀ i : ℕ, 0 ≤ X i ω := ae_all_iff.mpr fun i ↦ ae_iff.mpr (by
    rw [show {a | ¬ 0 ≤ X i a} = X i ⁻¹' Set.Iio 0 from by ext a; simp,
      ← Measure.map_apply (hX i) measurableSet_Iio, hmap i, h0])
  have hslln := strong_law_ae X ((integrable_map_measure aestronglyMeasurable_id
    (hX 0).aemeasurable).mp (hmap 0 ▸ hint)) hindep fun i ↦
    ⟨(hX i).aemeasurable, (hX 0).aemeasurable, by rw [hmap i, hmap 0]⟩
  rw [show P[X 0] = ∫ y : ℝ, y ∂μ from (integral_map (hX 0).aemeasurable
    aestronglyMeasurable_id).symm.trans (by rw [hmap 0]; rfl)] at hslln
  filter_upwards [hnonneg, tendsto_kolmogorovSmirnovDist_empiricalMeasure_ae hX hmap hindep,
    hslln] with ω hω_nn hω_ks hω_mean
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, N₀, _, hcore⟩ :=
    exists_delta_nat_norm_empTttTransform_sub_lt h0 hint hmono hpos hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hω_ks δ hδ
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hω_mean.comp (tendsto_add_atTop_nat 1)) δ hδ
  refine ⟨max N₀ (max N₁ N₂), fun n hn ↦ ?_⟩
  have h1 := hN₁ n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (kolmogorovSmirnovDist_nonneg _ _)] at h1
  have hks_lt : kolmogorovSmirnovDist
      (empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ X i ω) : Measure ℝ) μ < δ := by
    simpa only [kolmogorovSmirnovDist_def, ← empiricalCdf_def,
      empiricalCdf_eq_empiricalCdfOfFintype, empiricalCdfOfFintype_def] using h1
  have hmean_lt : |(∑ i : Fin (n + 1), X i ω) / ((n + 1 : ℕ) : ℝ) - ∫ y : ℝ, y ∂μ| < δ := by
    simpa only [Function.comp_def, Real.dist_eq, smul_eq_mul, inv_mul_eq_div,
      ← Fin.sum_univ_eq_sum_range] using
      hN₂ n (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  simpa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using
    hcore (n + 1) (by omega) (fun i : Fin (n + 1) ↦ X i ω) (fun i ↦ hω_nn i.1) hks_lt hmean_lt

/-- Uniform strong consistency of `empDelta` to `T_ν - T_μ` (Section 2.1, line 265). -/
theorem tendsto_norm_empDelta_sub_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ0 : μ (Set.Iio 0) = 0) (hμint : Integrable id μ)
    (hμmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Set.Ioo 0 1)) (hμpos : ∀ x > 0, 0 < cdf μ x)
    (hν0 : ν (Set.Iio 0) = 0) (hνint : Integrable id ν)
    (hνmono : StrictMonoOn (cdf ν) (cdf ν ⁻¹' Set.Ioo 0 1)) (hνpos : ∀ x > 0, 0 < cdf ν x)
    {X Y : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hXmap : ∀ i, P.map (X i) = μ)
    (hXindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P) (hY : ∀ j, Measurable (Y j))
    (hYmap : ∀ j, P.map (Y j) = ν) (hYindep : Pairwise fun i j ↦ IndepFun (Y i) (Y j) P) :
    ∀ᵐ ω ∂P, Tendsto (fun p : ℕ × ℕ ↦ ‖empDelta (fun i : Fin (p.1 + 1) ↦ X i ω)
      (fun j : Fin (p.2 + 1) ↦ Y j ω) - (tttContinuousMap hν0 hνint hνmono hνpos -
        tttContinuousMap hμ0 hμint hμmono hμpos)‖) atTop (𝓝 0) := by
  filter_upwards [tendsto_norm_empTttTransform_sub_ae hμ0 hμint hμmono hμpos hX hXmap hXindep,
    tendsto_norm_empTttTransform_sub_ae hν0 hνint hνmono hνpos hY hYmap hYindep] with ω hXω hYω
  exact tendsto_prod_le_add_zero (fun _ ↦ norm_nonneg _)
    (fun _ ↦ norm_empDelta_sub_le _ _ _ _) hXω hYω

/-- Uniform strong consistency of `empExcessWealth` to `excessWealthContinuousMap` (L351). -/
theorem tendsto_norm_empExcessWealth_sub_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ] (h0 : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Set.Ioo 0 1))
    (hpos : ∀ x > 0, 0 < cdf μ x) {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hmap : ∀ i, P.map (X i) = μ) (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ‖empExcessWealth (fun i : Fin (n + 1) ↦ X i ω) -
      excessWealthContinuousMap h0 hint hmono hpos‖) atTop (𝓝 0) := by
  filter_upwards [tendsto_norm_empTttTransform_sub_ae h0 hint hmono hpos hX hmap hindep] with ω hω
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hω.const_mul 2) (fun _ ↦ norm_nonneg _) fun _ ↦
      norm_empExcessWealth_sub_le h0 hint hmono hpos _

/-- Uniform strong consistency of `empEwDelta` to `W_ν - W_μ` (Section 5, line 351). -/
theorem tendsto_norm_empEwDelta_sub_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ0 : μ (Set.Iio 0) = 0) (hμint : Integrable id μ)
    (hμmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Set.Ioo 0 1)) (hμpos : ∀ x > 0, 0 < cdf μ x)
    (hν0 : ν (Set.Iio 0) = 0) (hνint : Integrable id ν)
    (hνmono : StrictMonoOn (cdf ν) (cdf ν ⁻¹' Set.Ioo 0 1)) (hνpos : ∀ x > 0, 0 < cdf ν x)
    {X Y : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hXmap : ∀ i, P.map (X i) = μ)
    (hXindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P) (hY : ∀ j, Measurable (Y j))
    (hYmap : ∀ j, P.map (Y j) = ν) (hYindep : Pairwise fun i j ↦ IndepFun (Y i) (Y j) P) :
    ∀ᵐ ω ∂P, Tendsto (fun p : ℕ × ℕ ↦ ‖empEwDelta (fun i : Fin (p.1 + 1) ↦ X i ω)
      (fun j : Fin (p.2 + 1) ↦ Y j ω) - (excessWealthContinuousMap hν0 hνint hνmono hνpos -
        excessWealthContinuousMap hμ0 hμint hμmono hμpos)‖) atTop (𝓝 0) := by
  filter_upwards [tendsto_norm_empExcessWealth_sub_ae hμ0 hμint hμmono hμpos hX hXmap hXindep,
    tendsto_norm_empExcessWealth_sub_ae hν0 hνint hνmono hνpos hY hYmap hYindep] with ω hXω hYω
  exact tendsto_prod_le_add_zero (fun _ ↦ norm_nonneg _)
    (fun _ ↦ norm_empEwDelta_sub_le _ _ _ _) hXω hYω

/-- Uniform strong consistency of `empScaledTtt` to `scaledTttContinuousMap` (Section 4). -/
theorem tendsto_norm_empScaledTtt_sub_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ] (h0 : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Set.Ioo 0 1))
    (hpos : ∀ x > 0, 0 < cdf μ x) (hm : 0 < ∫ x : ℝ, x ∂μ) {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, P.map (X i) = μ)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ‖empScaledTtt (fun i : Fin (n + 1) ↦ X i ω) -
      scaledTttContinuousMap h0 hint hmono hpos hm‖) atTop (𝓝 0) := by
  filter_upwards [tendsto_norm_empTttTransform_sub_ae h0 hint hmono hpos hX hmap hindep] with ω hω
  rw [Metric.tendsto_atTop] at hω ⊢; intro ε hε
  obtain ⟨N, hN⟩ :=
    hω _ (scaledTttTol_pos hm (norm_nonneg (tttContinuousMap h0 hint hmono hpos)) hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hlt := hN n hn; rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt ⊢
  exact norm_empScaledTtt_sub_lt h0 hint hmono hpos hm _ hε hlt

/-! ### Triangular-array convergence in probability -/

private lemma measureReal_mean_sub_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) {Z : Fin n → Ω → ℝ} {m C δ : ℝ} (hδ : 0 < δ)
    (hZ_meas : ∀ i, Measurable (Z i)) (hZ_bd : ∀ i ω, |Z i ω| ≤ C)
    (hindep : Pairwise fun i j ↦ IndepFun (Z i) (Z j) P) (hmean : ∀ i, ∫ ω, Z i ω ∂P = m) :
    P.real {ω | δ ≤ |((n : ℝ)⁻¹ * ∑ i : Fin n, Z i ω) - m|} ≤ C ^ 2 / ((n : ℝ) * δ ^ 2) := by
  have hZ_lp : ∀ i, MemLp (Z i) 2 P := fun i ↦ MemLp.of_bound (hZ_meas i).aestronglyMeasurable
    C (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hZ_bd i ω)
  let W : Ω → ℝ := fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Z i ω
  have hW_lp : MemLp W 2 P := (memLp_finsetSum Finset.univ fun i _ ↦ hZ_lp i).const_mul _
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hW_mean : P[W] = m := by
    dsimp [W]; rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hZ_lp i).integrable
      one_le_two]; simp_rw [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; field_simp [hn_pos.ne']
  have hsum : ∑ i : Fin n, Var[Z i; P] ≤ (n : ℝ) * C ^ 2 := by
    have hle : ∀ i, Var[Z i; P] ≤ C ^ 2 := fun i ↦ by
      simpa [show ((C - -C) / 2) ^ 2 = C ^ 2 by ring] using variance_le_sq_of_bounded
        (ae_of_all _ fun ω ↦ abs_le.mp (hZ_bd i ω)) (hZ_meas i).aemeasurable
    exact (Finset.sum_le_sum fun i _ ↦ hle i).trans_eq (by simp)
  have hVarW : Var[W; P] ≤ C ^ 2 / n := by
    dsimp [W]; rw [variance_const_mul, variance_fun_sum hZ_lp]
    have heq : ∑ i : Fin n, ∑ j : Fin n, cov[Z i, Z j; P] = ∑ i : Fin n, Var[Z i; P] :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.sum_eq_single i (fun j _ hji ↦ (hindep hji.symm).covariance_eq_zero (hZ_lp i)
          (hZ_lp j)) (by simp), covariance_self (hZ_meas i).aemeasurable]
    rw [heq]; exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
      (by field_simp [hn_pos.ne'])
  have hcheb := ENNReal.toReal_mono ENNReal.ofReal_ne_top (meas_ge_le_variance_div_sq hW_lp hδ)
  rw [← measureReal_def, hW_mean,
    ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at hcheb
  exact hcheb.trans ((div_le_div_of_nonneg_right hVarW (sq_nonneg _)).trans_eq (div_div _ _ _))

lemma tendsto_measureReal_kolmogorovSmirnovDist {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {n : ℕ → ℕ} (hn_top : Tendsto n atTop atTop) [∀ k, NeZero (n k)]
    {X : ∀ k, Fin (n k) → Ω → ℝ} (hX : ∀ k i, Measurable (X k i))
    (hmap : ∀ k i, P.map (X k i) = μ)
    (hindep : ∀ k, Pairwise fun i j ↦ IndepFun (X k i) (X k j) P) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun k ↦ P.real {ω | δ ≤ kolmogorovSmirnovDist
      (empiricalMeasureOfFintype (fun i ↦ X k i ω) : Measure ℝ) μ}) atTop (𝓝 0) := by
  obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt (half_pos hδ)
  set m : ℕ := max 2 (m₀ + 1); have hm2 : 2 ≤ m := le_max_left 2 _
  let q : ℕ → ℝ := fun j ↦ μ.quantile ((j : ℝ) / m)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn_top) :
      Tendsto (fun k ↦ (2 * (m : ℝ) / (δ / 2) ^ 2) / (n k : ℝ)) atTop (𝓝 0))
    (fun _ ↦ measureReal_nonneg) fun k ↦ ?_
  let Phat : Ω → Measure ℝ := fun ω ↦ (empiricalMeasureOfFintype (fun i ↦ X k i ω) : Measure ℝ)
  have hsub : {ω | δ ≤ kolmogorovSmirnovDist (Phat ω) μ} ⊆ ⋃ j ∈ Finset.Ico 1 m,
      ({ω | δ / 2 ≤ |(Phat ω).real (Set.Iic (q j)) - μ.real (Set.Iic (q j))|} ∪
        {ω | δ / 2 ≤ |(Phat ω).real (Set.Iio (q j)) - μ.real (Set.Iio (q j))|}) := fun ω hω ↦ by
    have h1m : 1 / (m : ℝ) < δ / 2 := (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast le_max_right 2 _)).trans_lt hm₀
    have hsup : δ / 2 ≤ (Finset.Ico 1 m).sup' (Finset.nonempty_Ico.mpr (by omega)) fun j ↦
        max |(Phat ω).real (Set.Iic (q j)) - μ.real (Set.Iic (q j))|
          |(Phat ω).real (Set.Iio (q j)) - μ.real (Set.Iio (q j))| := by
      dsimp only [q]; linarith [show δ ≤ kolmogorovSmirnovDist (Phat ω) μ from hω,
        kolmogorovSmirnovDist_le_inv_add_sup_quantile (Phat ω) μ hm2]
    obtain ⟨j, hj, hjm⟩ := (Finset.le_sup'_iff _).mp hsup
    exact Set.mem_iUnion₂.mpr ⟨j, hj, le_max_iff.mp hjm⟩
  have hterm : ∀ (B : Set ℝ), MeasurableSet B →
      P.real {ω | δ / 2 ≤ |(Phat ω).real B - μ.real B|} ≤ 1 / ((n k : ℝ) * (δ / 2) ^ 2) :=
    fun B hB ↦ by
      let Z : Fin (n k) → Ω → ℝ := fun i ω ↦ B.indicator (1 : ℝ → ℝ) (X k i ω)
      have hZ_eq : ∀ ω, (Phat ω).real B = (n k : ℝ)⁻¹ * ∑ i : Fin (n k), Z i ω := fun ω ↦ by
        rw [measureReal_def, empiricalMeasureOfFintype_apply hB, ENNReal.toReal_mul,
          ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fin,
          ENNReal.toReal_sum fun i _ ↦ by by_cases h : X k i ω ∈ B <;> simp [h]]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : X k i ω ∈ B <;> simp [Z, h]
      simp_rw [hZ_eq]
      simpa only [one_pow] using measureReal_mean_sub_ge_le (NeZero.pos (n k)) (half_pos hδ)
        (C := 1) (Z := Z) (fun i ↦ (measurable_const.indicator hB).comp (hX k i))
        (fun i ω ↦ by by_cases h : X k i ω ∈ B <;> simp [Z, h])
        (fun i j hij ↦ (hindep k hij).comp (measurable_const.indicator hB)
          (measurable_const.indicator hB)) fun i ↦ by
          rw [show Z i = (X k i ⁻¹' B).indicator (1 : Ω → ℝ) from by
            ext ω; by_cases h : X k i ω ∈ B <;> simp [Z, h],
            integral_indicator_one (hX k i hB), ← map_measureReal_apply (hX k i) hB, hmap]
  refine ((measureReal_mono hsub (measure_ne_top P _)).trans
    ((measureReal_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum fun _ _ ↦ (measureReal_union_le _ _).trans
        (add_le_add (hterm _ measurableSet_Iic) (hterm _ measurableSet_Iio))))).trans ?_
  simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hm1 : ((m - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
  exact (mul_le_mul_of_nonneg_right hm1 (by positivity)).trans_eq (by ring)

lemma tendsto_measureReal_sampleMean_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {n : ℕ → ℕ} (hn_top : Tendsto n atTop atTop) (hn1 : ∀ k, 1 ≤ n k)
    {X : ∀ k, Fin (n k) → Ω → ℝ} (hX : ∀ k i, Measurable (X k i))
    (hmap : ∀ k i, P.map (X k i) = μ)
    (hindep : ∀ k, Pairwise fun i j ↦ IndepFun (X k i) (X k j) P) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun k ↦ P.real {ω | δ ≤ |(∑ i : Fin (n k), X k i ω) / (n k : ℝ) - ∫ y, y ∂μ|})
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro η hη
  let fK : ℕ → ℝ → ℝ := fun K ↦ truncation id (K : ℝ)
  have hfK_meas : ∀ K : ℕ, Measurable (fK K) := fun K ↦ measurable_id.indicator measurableSet_Ioc
  have htail_lim : Tendsto (fun K : ℕ ↦ ∫ y : ℝ, |y - fK K y| ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero ℝ ℝ]
    refine tendsto_integral_of_dominated_convergence (fun y : ℝ ↦ |y|) (fun K ↦
      (continuous_abs.measurable.comp (measurable_id.sub (hfK_meas K))).aestronglyMeasurable)
      hint.norm (fun K ↦ ae_of_all _ fun y ↦ by
        by_cases hy : y ∈ Set.Ioc (-(K : ℝ)) K <;> simp [Real.norm_eq_abs, fK, truncation, hy])
      (ae_of_all _ fun y ↦ tendsto_const_nhds.congr' <| by
        obtain ⟨K₀, hK₀⟩ := exists_nat_gt |y|
        exact (eventually_ge_atTop K₀).mono fun K hK ↦ by
          dsimp [fK]; rw [truncation_eq_self (hK₀.trans_le (by exact_mod_cast hK)),
            id_eq, sub_self, abs_zero])
  set η₀ : ℝ := min η 1; have hη₀ : 0 < η₀ := lt_min hη zero_lt_one
  obtain ⟨K, hK_lt⟩ := eventually_atTop.mp (htail_lim.eventually (gt_mem_nhds
    (by positivity : 0 < η₀ * δ / 8)))
  have hfK_int : Integrable (fK K) μ := aestronglyMeasurable_id.integrable_truncation
  have hZ_int_μ : Integrable (fun y : ℝ ↦ y - fK K y) μ := hint.sub hfK_int
  have hsplit_μ : ∫ y : ℝ, y ∂μ = (∫ y, fK K y ∂μ) + ∫ y, (y - fK K y) ∂μ := by
    rw [← integral_add hfK_int hZ_int_μ]; congr 1; ext y; ring
  have htail_lt : ∫ y, |y - fK K y| ∂μ < η₀ * δ / 8 := hK_lt K le_rfl
  have hmean_Z_lt : |∫ y, (y - fK K y) ∂μ| < δ / 3 := abs_integral_le_integral_abs.trans_lt
    (htail_lt.trans_le (by have : η₀ ≤ 1 := min_le_right _ _; nlinarith))
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_const_nhds.div_atTop
    ((tendsto_natCast_atTop_atTop.comp hn_top).atTop_mul_const
      (by positivity : 0 < (δ / 3) ^ 2))).eventually (gt_mem_nhds
      (by positivity : 0 < η / 2)) : ∀ᶠ k in atTop, (K : ℝ) ^ 2 / ((n k : ℝ) * (δ / 3) ^ 2) < η / 2)
  refine ⟨N, fun k hk ↦ ?_⟩; rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  let Y : Fin (n k) → Ω → ℝ := fun i ω ↦ fK K (X k i ω)
  let Z : Fin (n k) → Ω → ℝ := fun i ω ↦ X k i ω - Y i ω
  have hmap_int : ∀ {g : ℝ → ℝ}, Measurable g → ∀ i, ∫ ω, g (X k i ω) ∂P = ∫ y, g y ∂μ :=
    fun hg i ↦
      (integral_map (hX k i).aemeasurable hg.aestronglyMeasurable).symm.trans (by rw [hmap])
  have hsub : {ω | δ ≤ |(∑ i : Fin (n k), X k i ω) / (n k : ℝ) - ∫ y, y ∂μ|} ⊆
      {ω | δ / 3 ≤ |((n k : ℝ)⁻¹ * ∑ i : Fin (n k), Y i ω) - ∫ y, fK K y ∂μ|} ∪
      {ω | δ / 3 ≤ |(n k : ℝ)⁻¹ * ∑ i : Fin (n k), Z i ω|} := fun ω hω ↦ by
    by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot hω ⊢
    have hsum : (∑ i : Fin (n k), X k i ω) = (∑ i, Y i ω) + ∑ i, Z i ω := by
      rw [← Finset.sum_add_distrib]; simp [Z]
    rw [show (∑ i : Fin (n k), X k i ω) / (n k : ℝ) - ∫ y, y ∂μ =
        (((n k : ℝ)⁻¹ * ∑ i, Y i ω) - ∫ y, fK K y ∂μ) + ((n k : ℝ)⁻¹ * ∑ i, Z i ω) -
        ∫ y, (y - fK K y) ∂μ by rw [hsum, hsplit_μ, div_eq_inv_mul, mul_add]; ring] at hω
    linarith [abs_sub ((((n k : ℝ)⁻¹ * ∑ i, Y i ω) - ∫ y, fK K y ∂μ) + (n k : ℝ)⁻¹ * ∑ i, Z i ω)
      (∫ y, (y - fK K y) ∂μ), abs_add_le ((n k : ℝ)⁻¹ * ∑ i, Y i ω - ∫ y, fK K y ∂μ)
      ((n k : ℝ)⁻¹ * ∑ i, Z i ω), hnot.1, hnot.2, hmean_Z_lt]
  have hprobY : P.real {ω | δ / 3 ≤ |((n k : ℝ)⁻¹ * ∑ i : Fin (n k), Y i ω) -
      ∫ y, fK K y ∂μ|} < η / 2 := (measureReal_mean_sub_ge_le (hn1 k) (δ := δ / 3) (by positivity)
    (Z := Y) (fun i ↦ (hfK_meas K).comp (hX k i)) (fun i ω ↦ by
      simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) K)] using
        abs_truncation_le_bound id (K : ℝ) (X k i ω))
    (fun i j hij ↦ (hindep k hij).comp (hfK_meas K) (hfK_meas K))
    (hmap_int (hfK_meas K))).trans_lt (hN k hk)
  have hprobZ : P.real {ω | δ / 3 ≤ |(n k : ℝ)⁻¹ * ∑ i : Fin (n k), Z i ω|} < η / 2 := by
    let g : Ω → ℝ := fun ω ↦ (n k : ℝ)⁻¹ * ∑ i : Fin (n k), |Z i ω|
    have hZi_int : ∀ i, Integrable (fun ω ↦ |Z i ω|) P := fun i ↦ (integrable_map_measure
      (continuous_abs.measurable.comp (measurable_id.sub (hfK_meas K))).aestronglyMeasurable
      (hX k i).aemeasurable).mp (hmap k i ▸ hZ_int_μ.abs)
    have := mul_meas_ge_le_integral_of_nonneg (f := g) (ae_of_all P fun ω ↦ mul_nonneg
      (by positivity) (Finset.sum_nonneg fun i _ ↦ abs_nonneg _))
      ((integrable_finsetSum Finset.univ fun i _ ↦ hZi_int i).const_mul _) (δ / 3)
    have hsubZ : {ω | δ / 3 ≤ |(n k : ℝ)⁻¹ * ∑ i : Fin (n k), Z i ω|} ⊆ {ω | δ / 3 ≤ g ω} :=
      fun ω (hω : δ / 3 ≤ |(n k : ℝ)⁻¹ * ∑ i : Fin (n k), Z i ω|) ↦ hω.trans (by
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity))
    have hg_eq : ∫ ω, g ω ∂P = ∫ y, |y - fK K y| ∂μ := by
      dsimp [g]; rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hZi_int i]
      simp_rw [show ∀ i, ∫ ω, |Z i ω| ∂P = ∫ y, |y - fK K y| ∂μ from
          hmap_int (continuous_abs.measurable.comp (measurable_id.sub (hfK_meas K))),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [(show (n k : ℝ) ≠ 0 by exact_mod_cast (by have := hn1 k; omega : n k ≠ 0))]
    exact (measureReal_mono hsubZ).trans_lt (by have : η₀ ≤ η := min_le_left _ _; nlinarith)
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans_lt (by linarith)

private lemma tendsto_measureReal_add_le {Ω E₁ E₂ E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    [NormedAddCommGroup E] {f₁ : ℕ → Ω → E₁} {f₂ : ℕ → Ω → E₂} {F : ℕ → Ω → E}
    {g₁ : E₁} {g₂ : E₂} {G : E} {ε : ℝ} (hbd : ∀ k ω, ‖F k ω - G‖ ≤ ‖f₁ k ω - g₁‖ + ‖f₂ k ω - g₂‖)
    (h₁ : Tendsto (fun k ↦ P.real {ω | ε / 2 ≤ ‖f₁ k ω - g₁‖}) atTop (𝓝 0))
    (h₂ : Tendsto (fun k ↦ P.real {ω | ε / 2 ≤ ‖f₂ k ω - g₂‖}) atTop (𝓝 0)) :
    Tendsto (fun k ↦ P.real {ω | ε ≤ ‖F k ω - G‖}) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using h₁.add h₂)
    (fun _ ↦ measureReal_nonneg) fun k ↦ (measureReal_mono (fun ω hω ↦ by
      by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot hω
      linarith [hbd k ω]) (measure_ne_top P _)).trans (measureReal_union_le _ _)

private lemma tendsto_measureReal_of_imp {Ω E₁ E₂ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] {f : ℕ → Ω → E₁}
    {F : ℕ → Ω → E₂} {g : E₁} {G : E₂} {δ ε : ℝ} (hbd : ∀ k ω, ‖f k ω - g‖ < δ → ‖F k ω - G‖ < ε)
    (h : Tendsto (fun k ↦ P.real {ω | δ ≤ ‖f k ω - g‖}) atTop (𝓝 0)) :
    Tendsto (fun k ↦ P.real {ω | ε ≤ ‖F k ω - G‖}) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ ↦ measureReal_nonneg) fun k ↦ measureReal_mono (fun ω hω ↦ by
      by_contra hnot; exact not_lt.mpr hω (hbd k ω (not_le.mp hnot))) (measure_ne_top P _)

/-- Uniform convergence in probability of `empTttTransform` for triangular arrays. -/
theorem tendsto_measureReal_norm_empTttTransform_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ)
    (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Set.Ioo 0 1)) (hpos : ∀ x > 0, 0 < cdf μ x)
    {n : ℕ → ℕ} (hn_top : Tendsto n atTop atTop) (hn1 : ∀ k, 1 ≤ n k)
    {X : ∀ k, Fin (n k) → Ω → ℝ} (hX : ∀ k i, Measurable (X k i)) (hmap : ∀ k i, P.map (X k i) = μ)
    (hindep : ∀ k, Pairwise fun i j ↦ IndepFun (X k i) (X k j) P) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦ P.real {ω | ε ≤ ‖empTttTransform (fun i ↦ X k i ω) -
      tttContinuousMap h0 hint hmono hpos‖}) atTop (𝓝 0) := by
  let : ∀ k, NeZero (n k) := fun k ↦ ⟨by have := hn1 k; omega⟩
  obtain ⟨δ, hδ, N₀, _, hcore⟩ := exists_delta_nat_norm_empTttTransform_sub_lt h0 hint hmono hpos hε
  let E_neg : ℕ → Set Ω := fun k ↦ ⋃ i : Fin (n k), {ω | X k i ω < 0}
  have hE_neg : ∀ k, P.real (E_neg k) = 0 := fun k ↦ by
    have hnull : P (E_neg k) = 0 := measure_iUnion_null fun i ↦ by
      rw [show {ω | X k i ω < 0} = X k i ⁻¹' Set.Iio 0 from rfl,
        ← Measure.map_apply (hX k i) measurableSet_Iio, hmap k i, h0]
    simp [measureReal_def, hnull]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
    simpa only [add_zero] using (tendsto_measureReal_kolmogorovSmirnovDist hn_top hX hmap
      hindep hδ).add (tendsto_measureReal_sampleMean_sub hint hn_top hn1 hX hmap hindep hδ))
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hn_top.eventually_ge_atTop N₀] with k hk
  have hsub : {ω | ε ≤ ‖empTttTransform (fun i ↦ X k i ω) -
      tttContinuousMap h0 hint hmono hpos‖} ⊆ E_neg k ∪ {ω | δ ≤ kolmogorovSmirnovDist
        (empiricalMeasureOfFintype (fun i ↦ X k i ω) : Measure ℝ) μ} ∪
        {ω | δ ≤ |(∑ i, X k i ω) / (n k : ℝ) - ∫ y, y ∂μ|} := fun ω hω ↦ by
    by_contra hnot; simp only [Set.mem_union, not_or] at hnot
    exact not_lt.mpr hω (hcore (n k) hk (fun i ↦ X k i ω) (fun i ↦ not_lt.mp fun hi ↦
      hnot.1.1 (Set.mem_iUnion.mpr ⟨i, hi⟩)) (not_le.mp hnot.1.2) (not_le.mp hnot.2))
  have h1 := measureReal_union_le (μ := P) (E_neg k ∪ {ω | δ ≤ kolmogorovSmirnovDist
    (empiricalMeasureOfFintype (fun i ↦ X k i ω) : Measure ℝ) μ})
    {ω | δ ≤ |(∑ i, X k i ω) / (n k : ℝ) - ∫ y, y ∂μ|}
  have h2 := measureReal_union_le (μ := P) (E_neg k) {ω | δ ≤ kolmogorovSmirnovDist
    (empiricalMeasureOfFintype (fun i ↦ X k i ω) : Measure ℝ) μ}
  linarith [measureReal_mono hsub (measure_ne_top P _), hE_neg k]

/-- Uniform convergence in probability of `empDelta` for triangular arrays. -/
theorem tendsto_measureReal_norm_empDelta_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ0 : μ (Set.Iio 0) = 0) (hμint : Integrable id μ)
    (hμmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Set.Ioo 0 1)) (hμpos : ∀ x > 0, 0 < cdf μ x)
    (hν0 : ν (Set.Iio 0) = 0) (hνint : Integrable id ν)
    (hνmono : StrictMonoOn (cdf ν) (cdf ν ⁻¹' Set.Ioo 0 1)) (hνpos : ∀ x > 0, 0 < cdf ν x)
    {n m : ℕ → ℕ} (hn_top : Tendsto n atTop atTop) (hm_top : Tendsto m atTop atTop)
    (hn1 : ∀ k, 1 ≤ n k) (hm1 : ∀ k, 1 ≤ m k)
    {X : ∀ k, Fin (n k) → Ω → ℝ} {Y : ∀ k, Fin (m k) → Ω → ℝ}
    (hX : ∀ k i, Measurable (X k i)) (hXmap : ∀ k i, P.map (X k i) = μ)
    (hXindep : ∀ k, Pairwise fun i j ↦ IndepFun (X k i) (X k j) P)
    (hY : ∀ k j, Measurable (Y k j)) (hYmap : ∀ k j, P.map (Y k j) = ν)
    (hYindep : ∀ k, Pairwise fun i j ↦ IndepFun (Y k i) (Y k j) P) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦ P.real {ω | ε ≤ ‖empDelta (fun i ↦ X k i ω) (fun j ↦ Y k j ω) -
      (tttContinuousMap hν0 hνint hνmono hνpos -
        tttContinuousMap hμ0 hμint hμmono hμpos)‖}) atTop (𝓝 0) :=
  tendsto_measureReal_add_le (fun _ _ ↦ norm_empDelta_sub_le _ _ _ _)
    (tendsto_measureReal_norm_empTttTransform_sub hν0 hνint hνmono hνpos hm_top hm1 hY hYmap
      hYindep (half_pos hε))
    (tendsto_measureReal_norm_empTttTransform_sub hμ0 hμint hμmono hμpos hn_top hn1 hX hXmap
      hXindep (half_pos hε))

/-- Uniform convergence in probability of `empExcessWealth` for triangular arrays. -/
theorem tendsto_measureReal_norm_empExcessWealth_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ)
    (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Set.Ioo 0 1)) (hpos : ∀ x > 0, 0 < cdf μ x)
    {n : ℕ → ℕ} (hn_top : Tendsto n atTop atTop) (hn1 : ∀ k, 1 ≤ n k)
    {X : ∀ k, Fin (n k) → Ω → ℝ} (hX : ∀ k i, Measurable (X k i)) (hmap : ∀ k i, P.map (X k i) = μ)
    (hindep : ∀ k, Pairwise fun i j ↦ IndepFun (X k i) (X k j) P) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦ P.real {ω | ε ≤ ‖empExcessWealth (fun i ↦ X k i ω) -
      excessWealthContinuousMap h0 hint hmono hpos‖}) atTop (𝓝 0) :=
  tendsto_measureReal_of_imp (fun _ _ h ↦
    (norm_empExcessWealth_sub_le h0 hint hmono hpos _).trans_lt (by linarith))
    (tendsto_measureReal_norm_empTttTransform_sub h0 hint hmono hpos hn_top hn1 hX hmap hindep
      (half_pos hε))

/-- Uniform convergence in probability of `empEwDelta` for triangular arrays. -/
theorem tendsto_measureReal_norm_empEwDelta_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ0 : μ (Set.Iio 0) = 0) (hμint : Integrable id μ)
    (hμmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Set.Ioo 0 1)) (hμpos : ∀ x > 0, 0 < cdf μ x)
    (hν0 : ν (Set.Iio 0) = 0) (hνint : Integrable id ν)
    (hνmono : StrictMonoOn (cdf ν) (cdf ν ⁻¹' Set.Ioo 0 1)) (hνpos : ∀ x > 0, 0 < cdf ν x)
    {n m : ℕ → ℕ} (hn_top : Tendsto n atTop atTop) (hm_top : Tendsto m atTop atTop)
    (hn1 : ∀ k, 1 ≤ n k) (hm1 : ∀ k, 1 ≤ m k)
    {X : ∀ k, Fin (n k) → Ω → ℝ} {Y : ∀ k, Fin (m k) → Ω → ℝ}
    (hX : ∀ k i, Measurable (X k i)) (hXmap : ∀ k i, P.map (X k i) = μ)
    (hXindep : ∀ k, Pairwise fun i j ↦ IndepFun (X k i) (X k j) P)
    (hY : ∀ k j, Measurable (Y k j)) (hYmap : ∀ k j, P.map (Y k j) = ν)
    (hYindep : ∀ k, Pairwise fun i j ↦ IndepFun (Y k i) (Y k j) P) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦ P.real {ω | ε ≤ ‖empEwDelta (fun i ↦ X k i ω) (fun j ↦ Y k j ω) -
      (excessWealthContinuousMap hν0 hνint hνmono hνpos -
        excessWealthContinuousMap hμ0 hμint hμmono hμpos)‖}) atTop (𝓝 0) :=
  tendsto_measureReal_add_le (fun _ _ ↦ norm_empEwDelta_sub_le _ _ _ _)
    (tendsto_measureReal_norm_empExcessWealth_sub hν0 hνint hνmono hνpos hm_top hm1 hY hYmap
      hYindep (half_pos hε))
    (tendsto_measureReal_norm_empExcessWealth_sub hμ0 hμint hμmono hμpos hn_top hn1 hX hXmap
      hXindep (half_pos hε))

/-- Uniform convergence in probability of `empScaledTtt` for triangular arrays. -/
theorem tendsto_measureReal_norm_empScaledTtt_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ] (h0 : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Set.Ioo 0 1))
    (hpos : ∀ x > 0, 0 < cdf μ x) (hm : 0 < ∫ x : ℝ, x ∂μ) {n : ℕ → ℕ}
    (hn_top : Tendsto n atTop atTop) (hn1 : ∀ k, 1 ≤ n k) {X : ∀ k, Fin (n k) → Ω → ℝ}
    (hX : ∀ k i, Measurable (X k i)) (hmap : ∀ k i, P.map (X k i) = μ)
    (hindep : ∀ k, Pairwise fun i j ↦ IndepFun (X k i) (X k j) P) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦ P.real {ω | ε ≤ ‖empScaledTtt (fun i ↦ X k i ω) -
      scaledTttContinuousMap h0 hint hmono hpos hm‖}) atTop (𝓝 0) :=
  tendsto_measureReal_of_imp (fun _ _ h ↦ norm_empScaledTtt_sub_lt h0 hint hmono hpos hm _ hε h)
    (tendsto_measureReal_norm_empTttTransform_sub h0 hint hmono hpos hn_top hn1 hX hmap hindep
      (scaledTttTol_pos hm (norm_nonneg _) hε))

/-! ### Assumption 1 compatibility and test divergence (L299, L338, L363) -/

/-- A finite `(2 + ε)`-th moment (`ε > 0`) implies integrability of `id`. -/
theorem integrable_id_of_finite_moment_two_add {μ : Measure ℝ} [IsFiniteMeasure μ] {ε : ℝ}
    (hε : 0 < ε) (h : Integrable (fun x : ℝ ↦ |x| ^ (2 + ε)) μ) : Integrable id μ :=
  ((integrable_const (1 : ℝ)).add h).mono' measurable_id.aestronglyMeasurable <|
    ae_of_all _ fun x ↦ by
      rw [id_eq, Real.norm_eq_abs]; rcases le_or_gt |x| 1 with hx | hx
      · exact hx.trans (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg x) _))
      · exact (Real.rpow_one |x|).symm.trans_le ((Real.rpow_le_rpow_of_exponent_le hx.le
          (by linarith)).trans (le_add_of_nonneg_left zero_le_one))

/-- A nonnegative integrable probability law with `F(0) = 0` has strictly positive mean. -/
theorem mean_pos_of_cdf_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcdf0 : cdf μ 0 = 0) (hint : Integrable id μ) : 0 < ∫ x : ℝ, x ∂μ := by
  have hae : ∀ᵐ x ∂μ, (0 : ℝ) < x := ae_iff.mpr (by
    convert ((ENNReal.toReal_eq_zero_iff _).mp (by rw [← measureReal_def, ← cdf_eq_real,
      hcdf0])).resolve_right (measure_ne_top μ _); simp [not_lt])
  refine lt_of_le_of_ne (integral_nonneg_of_ae (hae.mono fun _ h ↦ h.le)) fun heq ↦ ?_
  obtain ⟨_, hx0, hxz⟩ := (hae.and ((integral_eq_zero_iff_of_nonneg_ae
    (hae.mono fun _ h ↦ h.le) hint).mp heq.symm)).exists; exact hx0.ne' hxz

private lemma strictMonoOn_cdf_Ici_of_ass1HalfLine {μ : Measure ℝ} {f : ℝ → ℝ}
    (h : SatisfiesAss1HalfLine μ f) : StrictMonoOn (cdf μ) (Set.Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) h.contDiffOn_cdf.continuousOn fun x hx ↦ by
    rw [interior_Ici] at hx
    exact ((h.hasDerivWithinAt_cdf x hx.le).hasDerivAt (Ici_mem_nhds hx)).deriv ▸
      h.pos_density x hx.le

private lemma strictMonoOn_cdf_Ici_of_ass1Real {μ : Measure ℝ} {f : ℝ → ℝ}
    (h : SatisfiesAss1Real μ f) : StrictMonoOn (cdf μ) (Set.Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) h.contDiff_cdf.continuous.continuousOn fun x hx ↦ by
    rw [interior_Ici] at hx; have hd := h.hasDerivAt_cdf x
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hx.le hnot] at hd; exact hd.deriv ▸ h.pos_density x hx

private lemma strictMonoOn_cdf_Ioo_of_Ici {μ : Measure ℝ} (hcdf0 : cdf μ 0 = 0)
    (hIci : StrictMonoOn (cdf μ) (Set.Ici 0)) : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Set.Ioo 0 1) :=
  hIci.mono fun _ hx ↦ by_contra fun hnot ↦
    hx.1.not_ge (((monotone_cdf μ) (lt_of_not_ge hnot).le).trans_eq hcdf0)

/-- Strict monotonicity of `cdf μ` on `cdf μ ⁻¹' (0, 1)` under `SatisfiesAss1HalfLine`. -/
theorem strictMonoOn_cdf_of_ass1HalfLine {μ : Measure ℝ} {f : ℝ → ℝ}
    (h : SatisfiesAss1HalfLine μ f) : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Set.Ioo 0 1) :=
  strictMonoOn_cdf_Ioo_of_Ici h.cdf_zero (strictMonoOn_cdf_Ici_of_ass1HalfLine h)

/-- Strict positivity of `cdf μ` on `(0, ∞)` under `SatisfiesAss1HalfLine`. -/
theorem cdf_pos_of_pos_of_ass1HalfLine {μ : Measure ℝ} {f : ℝ → ℝ}
    (h : SatisfiesAss1HalfLine μ f) : ∀ x > 0, 0 < cdf μ x := fun _ hx ↦
  h.cdf_zero ▸ strictMonoOn_cdf_Ici_of_ass1HalfLine h le_rfl hx.le hx

/-- Strict monotonicity of `cdf μ` on `cdf μ ⁻¹' (0, 1)` under `SatisfiesAss1Real`. -/
theorem strictMonoOn_cdf_of_ass1Real {μ : Measure ℝ} {f : ℝ → ℝ}
    (h : SatisfiesAss1Real μ f) : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Set.Ioo 0 1) :=
  strictMonoOn_cdf_Ioo_of_Ici h.cdf_zero (strictMonoOn_cdf_Ici_of_ass1Real h)

/-- Strict positivity of `cdf μ` on `(0, ∞)` under `SatisfiesAss1Real`. -/
theorem cdf_pos_of_pos_of_ass1Real {μ : Measure ℝ} {f : ℝ → ℝ}
    (h : SatisfiesAss1Real μ f) : ∀ x > 0, 0 < cdf μ x := fun _ hx ↦
  h.cdf_zero ▸ strictMonoOn_cdf_Ici_of_ass1Real h le_rfl hx.le hx

private lemma resampleRate_le (a b : ℕ) : resampleRate a b ≤ a ∧ resampleRate a b ≤ b := by
  rw [resampleRate_def]; by_cases hz : (a : ℝ) + b = 0; · simp [hz]
  have hp : 0 < (a : ℝ) + b := lt_of_le_of_ne (by positivity) (Ne.symm hz)
  exact ⟨(div_le_iff₀ hp).mpr (by nlinarith [sq_nonneg (a : ℝ)]),
    (div_le_iff₀ hp).mpr (by nlinarith [sq_nonneg (b : ℝ)])⟩

lemma tendsto_nat_of_resampleRate {n m : ℕ → ℕ}
    (hrate : Tendsto (fun k ↦ resampleRate (n k) (m k)) atTop atTop) :
    Tendsto n atTop atTop ∧ Tendsto m atTop atTop :=
  ⟨tendsto_natCast_atTop_iff.mp (tendsto_atTop_mono (fun _ ↦ (resampleRate_le _ _).1) hrate),
   tendsto_natCast_atTop_iff.mp (tendsto_atTop_mono (fun _ ↦ (resampleRate_le _ _).2) hrate)⟩

private lemma tendsto_sqrt_atTop_comp {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun k ↦ Real.sqrt (f k)) atTop atTop := tendsto_atTop.mpr fun b ↦
  (hf.eventually_ge_atTop ((max 0 b) ^ 2)).mono fun _ h ↦
    (le_max_right 0 b).trans (Real.le_sqrt_of_sq_le h)

private lemma divergence_of_phiFunctional_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r : ℝ≥0∞} (hr : 1 ≤ r) {F : ℕ → Ω → C(I, ℝ)} {δ : C(I, ℝ)}
    (hpos : 0 < phiFunctional r δ) {scale : ℕ → ℝ} (hscale : Tendsto scale atTop atTop)
    (hconv : Tendsto (fun k ↦ P.real {ω | phiFunctional r δ / 2 ≤ ‖F k ω - δ‖}) atTop (𝓝 0))
    (M : ℝ) :
    Tendsto (fun k ↦ P.real {ω | M ≤ scale k * phiFunctional r (F k ω)}) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hconv) tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ (measureReal_mono (Set.subset_univ _)).trans_eq
      (by simp [measureReal_def]))
  filter_upwards [hscale.eventually_ge_atTop (max 0 (2 * M / phiFunctional r δ))] with k hk
  have hcov : Set.univ ⊆ {ω | phiFunctional r δ / 2 ≤ ‖F k ω - δ‖} ∪
      {ω | M ≤ scale k * phiFunctional r (F k ω)} := fun ω _ ↦ by
    by_cases hA : phiFunctional r δ / 2 ≤ ‖F k ω - δ‖; · exact Or.inl hA
    refine Or.inr (((show M = (2 * M / phiFunctional r δ) * (phiFunctional r δ / 2) by
      field_simp [hpos.ne']).trans_le (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hk)
      (half_pos hpos).le)).trans (mul_le_mul_of_nonneg_left ?_ ((le_max_left _ _).trans hk)))
    linarith [(abs_lt.mp ((abs_phiFunctional_sub_le hr (F k ω) δ).trans_lt (not_le.mp hA))).1]
  linarith [(by simp [measureReal_def] : (1 : ℝ) = P.real Set.univ).trans_le
    ((measureReal_mono hcov).trans (measureReal_union_le _ _))]

/-- **Lemma 1, Part 2** (`\label{lemmatest}`, L295): under `¬ TttOrderDom μ ν` and
`r_{n,m} → ∞`, `√r_{n,m} Φ_r(δ̂)` diverges in probability (`P(M ≤ √r_{n,m} Φ_r(δ̂)) → 1`). -/
theorem lemma_1_part2_divergence {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ0 : μ (Set.Iio 0) = 0) (hμint : Integrable id μ)
    (hμmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Set.Ioo 0 1)) (hμpos : ∀ x > 0, 0 < cdf μ x)
    (hν0 : ν (Set.Iio 0) = 0) (hνint : Integrable id ν)
    (hνmono : StrictMonoOn (cdf ν) (cdf ν ⁻¹' Set.Ioo 0 1)) (hνpos : ∀ x > 0, 0 < cdf ν x)
    (hH1 : ¬ TttOrderDom μ ν) {r : ℝ≥0∞} (hr : 1 ≤ r) {n m : ℕ → ℕ}
    (hrate : Tendsto (fun k ↦ resampleRate (n k) (m k)) atTop atTop) (hn1 : ∀ k, 1 ≤ n k)
    (hm1 : ∀ k, 1 ≤ m k) {X : ∀ k, Fin (n k) → Ω → ℝ} {Y : ∀ k, Fin (m k) → Ω → ℝ}
    (hX : ∀ k i, Measurable (X k i)) (hXmap : ∀ k i, P.map (X k i) = μ)
    (hXindep : ∀ k, Pairwise fun i j ↦ IndepFun (X k i) (X k j) P)
    (hY : ∀ k j, Measurable (Y k j)) (hYmap : ∀ k j, P.map (Y k j) = ν)
    (hYindep : ∀ k, Pairwise fun i j ↦ IndepFun (Y k i) (Y k j) P) (M : ℝ) :
    Tendsto (fun k ↦ P.real {ω | M ≤ Real.sqrt (resampleRate (n k) (m k)) *
      phiFunctional r (empDelta (fun i ↦ X k i ω) (fun j ↦ Y k j ω))}) atTop (𝓝 1) :=
  have hpos : 0 < phiFunctional r (tttContinuousMap hν0 hνint hνmono hνpos -
      tttContinuousMap hμ0 hμint hμmono hμpos) :=
    (not_tttOrderDom_iff_phiFunctional_pos hr fun _ ↦ by simp).mp hH1
  divergence_of_phiFunctional_tendsto hr hpos (tendsto_sqrt_atTop_comp hrate)
    (tendsto_measureReal_norm_empDelta_sub hμ0 hμint hμmono hμpos hν0 hνint hνmono hνpos
      (tendsto_nat_of_resampleRate hrate).1 (tendsto_nat_of_resampleRate hrate).2
      hn1 hm1 hX hXmap hXindep hY hYmap hYindep (half_pos hpos)) M

/-- **Lemma 1, Part 2** (`\label{lemmatest}`, L299 verbatim): `√r_{n,m} Φ̂_r →_p ∞` under
`¬ TttOrderDom μ ν` and `r_{n,m} → ∞`. -/
theorem lemma_1_part2_sqrt_rate_divergence {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ0 : μ (Set.Iio 0) = 0) (hμint : Integrable id μ)
    (hμmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Set.Ioo 0 1)) (hμpos : ∀ x > 0, 0 < cdf μ x)
    (hν0 : ν (Set.Iio 0) = 0) (hνint : Integrable id ν)
    (hνmono : StrictMonoOn (cdf ν) (cdf ν ⁻¹' Set.Ioo 0 1)) (hνpos : ∀ x > 0, 0 < cdf ν x)
    (hH1 : ¬ TttOrderDom μ ν) {r : ℝ≥0∞} (hr : 1 ≤ r) {n m : ℕ → ℕ}
    (hrate : Tendsto (fun k ↦ resampleRate (n k) (m k)) atTop atTop) (hn1 : ∀ k, 1 ≤ n k)
    (hm1 : ∀ k, 1 ≤ m k) {X : ∀ k, Fin (n k) → Ω → ℝ} {Y : ∀ k, Fin (m k) → Ω → ℝ}
    (hX : ∀ k i, Measurable (X k i)) (hXmap : ∀ k i, P.map (X k i) = μ)
    (hXindep : ∀ k, Pairwise fun i j ↦ IndepFun (X k i) (X k j) P)
    (hY : ∀ k j, Measurable (Y k j)) (hYmap : ∀ k j, P.map (Y k j) = ν)
    (hYindep : ∀ k, Pairwise fun i j ↦ IndepFun (Y k i) (Y k j) P) (M : ℝ) :
    Tendsto (fun k ↦ P.real {ω | M ≤ Real.sqrt (resampleRate (n k) (m k)) *
      (Real.sqrt (resampleRate (n k) (m k)) *
        phiFunctional r (empDelta (fun i ↦ X k i ω) (fun j ↦ Y k j ω)))}) atTop (𝓝 1) := by
  have hpos : 0 < phiFunctional r (tttContinuousMap hν0 hνint hνmono hνpos -
      tttContinuousMap hμ0 hμint hμmono hμpos) :=
    (not_tttOrderDom_iff_phiFunctional_pos hr fun _ ↦ by simp).mp hH1
  have hrw : ∀ k, Real.sqrt (resampleRate (n k) (m k)) * Real.sqrt (resampleRate (n k) (m k)) =
      resampleRate (n k) (m k) := fun k ↦
    Real.mul_self_sqrt (by rw [resampleRate_def]; positivity)
  simp_rw [← mul_assoc, hrw]
  exact divergence_of_phiFunctional_tendsto hr hpos hrate
    (tendsto_measureReal_norm_empDelta_sub hμ0 hμint hμmono hμpos hν0 hνint hνmono hνpos
      (tendsto_nat_of_resampleRate hrate).1 (tendsto_nat_of_resampleRate hrate).2
      hn1 hm1 hX hXmap hXindep hY hYmap hYindep (half_pos hpos)) M

/-- **Section 4 NBUE test divergence** (L338): under `¬ IsNBUE μ` and `n → ∞`,
`√n Φ_r(p ↦ p - S_{F_n}(p)) →_p ∞`. -/
theorem nbue_stat_divergence_under_H1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ] (h0 : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Set.Ioo 0 1))
    (hpos : ∀ x > 0, 0 < cdf μ x) (hm : 0 < ∫ x : ℝ, x ∂μ) (hH1 : ¬ IsNBUE μ) {r : ℝ≥0∞}
    (hr : 1 ≤ r) {n : ℕ → ℕ} (hn_top : Tendsto n atTop atTop) (hn1 : ∀ k, 1 ≤ n k)
    {X : ∀ k, Fin (n k) → Ω → ℝ} (hX : ∀ k i, Measurable (X k i)) (hmap : ∀ k i, P.map (X k i) = μ)
    (hindep : ∀ k, Pairwise fun i j ↦ IndepFun (X k i) (X k j) P) (M : ℝ) :
    Tendsto (fun k ↦ P.real {ω | M ≤ Real.sqrt (n k : ℝ) *
      phiFunctional r (⟨Subtype.val, continuous_subtype_val⟩ -
        empScaledTtt (fun i ↦ X k i ω))}) atTop (𝓝 1) := by
  have hphi : 0 < phiFunctional r
      (⟨Subtype.val, continuous_subtype_val⟩ - scaledTttContinuousMap h0 hint hmono hpos hm) :=
    (not_isNBUE_iff_phiFunctional_pos h0 hint hm hr fun _ ↦ by simp).mp hH1
  have hconv : Tendsto (fun k ↦ P.real {ω |
      phiFunctional r (⟨Subtype.val, continuous_subtype_val⟩ -
        scaledTttContinuousMap h0 hint hmono hpos hm) / 2 ≤
      ‖(⟨Subtype.val, continuous_subtype_val⟩ - empScaledTtt (fun i ↦ X k i ω)) -
        (⟨Subtype.val, continuous_subtype_val⟩ -
          scaledTttContinuousMap h0 hint hmono hpos hm)‖}) atTop (𝓝 0) := by
    simpa only [sub_sub_sub_cancel_left, norm_sub_rev] using
      tendsto_measureReal_norm_empScaledTtt_sub h0 hint hmono hpos hm hn_top hn1 hX hmap hindep
        (half_pos hphi)
  exact divergence_of_phiFunctional_tendsto hr hphi
    (tendsto_sqrt_atTop_comp (tendsto_natCast_atTop_atTop.comp hn_top)) hconv M

/-- **Section 5 excess wealth test divergence** (L363): under `¬ ExcessWealthDom μ ν` and
`r_{n,m} → ∞`, `√r_{n,m} Φ_r(W_{G_m} - W_{F_n}) →_p ∞`. -/
theorem ew_stat_divergence_under_H1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ0 : μ (Set.Iio 0) = 0) (hμint : Integrable id μ)
    (hμmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Set.Ioo 0 1)) (hμpos : ∀ x > 0, 0 < cdf μ x)
    (hν0 : ν (Set.Iio 0) = 0) (hνint : Integrable id ν)
    (hνmono : StrictMonoOn (cdf ν) (cdf ν ⁻¹' Set.Ioo 0 1)) (hνpos : ∀ x > 0, 0 < cdf ν x)
    (hH1 : ¬ ExcessWealthDom μ ν) {r : ℝ≥0∞} (hr : 1 ≤ r) {n m : ℕ → ℕ}
    (hrate : Tendsto (fun k ↦ resampleRate (n k) (m k)) atTop atTop) (hn1 : ∀ k, 1 ≤ n k)
    (hm1 : ∀ k, 1 ≤ m k) {X : ∀ k, Fin (n k) → Ω → ℝ} {Y : ∀ k, Fin (m k) → Ω → ℝ}
    (hX : ∀ k i, Measurable (X k i)) (hXmap : ∀ k i, P.map (X k i) = μ)
    (hXindep : ∀ k, Pairwise fun i j ↦ IndepFun (X k i) (X k j) P)
    (hY : ∀ k j, Measurable (Y k j)) (hYmap : ∀ k j, P.map (Y k j) = ν)
    (hYindep : ∀ k, Pairwise fun i j ↦ IndepFun (Y k i) (Y k j) P) (M : ℝ) :
    Tendsto (fun k ↦ P.real {ω | M ≤ Real.sqrt (resampleRate (n k) (m k)) *
      phiFunctional r (empEwDelta (fun i ↦ X k i ω) (fun j ↦ Y k j ω))}) atTop (𝓝 1) :=
  have hphi : 0 < phiFunctional r (excessWealthContinuousMap hν0 hνint hνmono hνpos -
      excessWealthContinuousMap hμ0 hμint hμmono hμpos) :=
    (not_excessWealthDom_iff_phiFunctional_pos hr fun _ ↦ by simp).mp hH1
  divergence_of_phiFunctional_tendsto hr hphi (tendsto_sqrt_atTop_comp hrate)
    (tendsto_measureReal_norm_empEwDelta_sub hμ0 hμint hμmono hμpos hν0 hνint hνmono hνpos
      (tendsto_nat_of_resampleRate hrate).1 (tendsto_nat_of_resampleRate hrate).2
      hn1 hm1 hX hXmap hXindep hY hYmap hYindep (half_pos hphi)) M

/-! ### Finite-sample null domination inequalities (L293, L331, L363) and L338 Erratum -/

/-- Null domination for the TTT order test (Section 3.1, line 293): under `TttOrderDom μ ν` and
`1 ≤ r ≤ ∞`, `√r_{n,m} Φ_r(δ̂) ≤ √r_{n,m} Φ_r(δ̂ - (T_ν - T_μ))`. -/
theorem ttt_null_domination {μ ν : Measure ℝ} (hH0 : TttOrderDom μ ν) {r : ℝ≥0∞} (hr : 1 ≤ r)
    {δ₀ : C(I, ℝ)} (hδ₀ : ∀ p : I, δ₀ p = tttTransform ν p - tttTransform μ p)
    {n m : ℕ} (x : Fin n → ℝ) (y : Fin m → ℝ) :
    Real.sqrt (resampleRate n m) * phiFunctional r (empDelta x y) ≤
      Real.sqrt (resampleRate n m) * phiFunctional r (empDelta x y - δ₀) := by
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  exact phiFunctional_le_sub_of_nonpos hr
    (fun p ↦ by rw [hδ₀ p]; linarith [(tttOrderDom_iff μ ν).mp hH0 p p.2]) (empDelta x y)

/-- Null domination for the NBUE test (Section 4, line 331): under `IsNBUE μ` and `1 ≤ r ≤ ∞`,
`√n Φ_r(p ↦ p - S_{F_n}(p)) ≤ √n Φ_r(S_μ - S_{F_n})`. -/
theorem nbue_null_domination {μ : Measure ℝ} [IsProbabilityMeasure μ] (h0 : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (hm : 0 < ∫ x : ℝ, x ∂μ) (hH0 : IsNBUE μ) {r : ℝ≥0∞} (hr : 1 ≤ r)
    {Sμ : C(I, ℝ)} (hSμ : ∀ p : I, Sμ p = scaledTttTransform μ p) {n : ℕ} (x : Fin n → ℝ) :
    Real.sqrt (n : ℝ) * phiFunctional r (⟨Subtype.val, continuous_subtype_val⟩ - empScaledTtt x) ≤
      Real.sqrt (n : ℝ) * phiFunctional r (Sμ - empScaledTtt x) := by
  have hnb : ∀ p : I, ((⟨Subtype.val, continuous_subtype_val⟩ : C(I, ℝ)) - Sμ) p ≤ 0 := fun p ↦ by
    change (p : ℝ) - Sμ p ≤ 0
    rw [hSμ p]
    linarith [(isNBUE_iff_scaledTttTransform h0 hint hm).mp hH0 p p.2]
  have heq : Sμ - empScaledTtt x =
      (⟨Subtype.val, continuous_subtype_val⟩ - empScaledTtt x) -
        (⟨Subtype.val, continuous_subtype_val⟩ - Sμ) := by
    ext p; simp
  rw [heq]
  exact mul_le_mul_of_nonneg_left (phiFunctional_le_sub_of_nonpos hr hnb _) (Real.sqrt_nonneg _)

/-- Null domination for the excess wealth test (Section 5, line 363): under `ExcessWealthDom μ ν`
and `1 ≤ r ≤ ∞`, `√r_{n,m} Φ_r(δ̂_ew) ≤ √r_{n,m} Φ_r(δ̂_ew - (W_ν - W_μ))`. -/
theorem ew_null_domination {μ ν : Measure ℝ} (hH0 : ExcessWealthDom μ ν) {r : ℝ≥0∞} (hr : 1 ≤ r)
    {δ₀ : C(I, ℝ)} (hδ₀ : ∀ p : I, δ₀ p = excessWealth ν p - excessWealth μ p)
    {n m : ℕ} (x : Fin n → ℝ) (y : Fin m → ℝ) :
    Real.sqrt (resampleRate n m) * phiFunctional r (empEwDelta x y) ≤
      Real.sqrt (resampleRate n m) * phiFunctional r (empEwDelta x y - δ₀) := by
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  exact phiFunctional_le_sub_of_nonpos hr
    (fun p ↦ by rw [hδ₀ p]; linarith [(excessWealthDom_iff μ ν).mp hH0 p p.2]) (empEwDelta x y)

/-- **Erratum (`manuscript-TTT_-_REV_-_bw.tex`, Section 4, line 338)**: the display inequality
writes `√n Φ_r(δ̂) ≤ √n Φ_r(S_{F_n} - S_F)` with reversed sign on the right-hand side (the true
bound in line 331 has `S_F - S_{F_n}`). For `F = Exp(1)` (which is NBUE with `S_F = id`), `n = 2`,
and sample `x = ![0, 1]`, `S_{F_2}(p) ≤ p` everywhere on `[0, 1]`, so `Φ_r(S_{F_2} - S_F) = 0`,
whereas `0 < Φ_r(id - S_{F_2})` for all `1 ≤ r ≤ ∞`. -/
theorem erratum_L338_nbue_sign_typo {r : ℝ≥0∞} (hr : 1 ≤ r) :
    let μ := expMeasure 1
    let x : Fin 2 → ℝ := ![0, 1]
    let idC : C(I, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
    let Sμ : C(I, ℝ) := idC
    IsNBUE μ ∧ (∀ p : I, Sμ p = scaledTttTransform μ p) ∧
      ¬ (Real.sqrt (2 : ℝ) * phiFunctional r (idC - empScaledTtt x) ≤
          Real.sqrt (2 : ℝ) * phiFunctional r (empScaledTtt x - Sμ)) := by
  intro μ x idC Sμ
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure one_pos
  have hS_eq : ∀ p : I, Sμ p = scaledTttTransform μ p := fun p ↦ by
    change (p : ℝ) = scaledTttTransform (expMeasure 1) p
    rw [scaledTttTransform_def, tttTransform_expMeasure_one p.2,
      TauCeti.Probability.integral_id_expMeasure one_pos, inv_one, div_one]
  have hnbue : IsNBUE μ := by
    rw [isNBUE_iff_scaledTttTransform (by
        have hpos : ∀ᵐ y ∂expMeasure 1, 0 < y := TauCeti.Probability.ae_pos_expMeasure 1
        exact measure_mono_null (fun y hy ↦ not_lt.mpr (Set.mem_Iio.mp hy).le) (ae_iff.mp hpos))
      ((TauCeti.Probability.integrable_pow_expMeasure one_pos 1).congr
        (ae_of_all _ fun y ↦ pow_one y))
      (by rw [TauCeti.Probability.integral_id_expMeasure one_pos]; positivity)]
    intro p hp
    rw [scaledTttTransform_def, tttTransform_expMeasure_one hp,
      TauCeti.Probability.integral_id_expMeasure one_pos, inv_one, div_one]
  refine ⟨hnbue, hS_eq, ?_⟩
  have hx_nn : ∀ i : Fin 2, 0 ≤ x i := fun i ↦ by fin_cases i <;> norm_num [x]
  have hsum : (∑ i : Fin 2, x i) = 1 := by simp [x, Fin.sum_univ_two]
  have hT1 : empTttTransform x 1 = 1 / 2 := by
    rw [empTttTransform_one_eq_sampleMean (n := 2) (by omega) x, hsum]; norm_num
  have hgrid1 : empTttGrid x 1 = 0 := by
    have hord0 : TauCeti.orderStatistic (0 : Fin 2) x = 0 := by
      refine le_antisymm ?_ ?_
      · rw [TauCeti.orderStatistic_le_iff]
        have h0mem : (0 : Fin 2) ∈ Finset.univ.filter (fun i : Fin 2 ↦ x i ≤ 0) := by
          simp [x]
        simpa using Finset.card_pos.mpr ⟨0, h0mem⟩
      · rw [TauCeti.orderStatistic_def]
        exact hx_nn _
    rw [empTttGrid_of_le (n := 2) (k := 1) le_rfl (by omega),
      totalTimeOnTest_of_mem (n := 2) (m := 1) le_rfl (by omega)]
    simp [hord0]
  have hhalf_zero : empTttTransform x ⟨1 / 2, by norm_num, by norm_num⟩ = 0 := by
    have := empTttTransform_nat_div (n := 2) (k := 1) (by omega) (by omega) x
    simpa [hgrid1] using this
  have hS_le : ∀ p : I, (empScaledTtt x - Sμ) p ≤ 0 := fun p ↦ by
    rw [ContinuousMap.sub_apply, empScaledTtt_apply, hT1]
    change (1 / 2 : ℝ)⁻¹ * empTttTransform x p - (p : ℝ) ≤ 0
    have h2 : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
    rw [h2]
    rcases le_or_gt (p : ℝ) (1 / 2) with hp | hp
    · have hmono : empTttTransform x p ≤ empTttTransform x ⟨1 / 2, by norm_num, by norm_num⟩ :=
        empTttTransform_mono hx_nn (show p ≤ ⟨1 / 2, by norm_num, by norm_num⟩ from hp)
      rw [hhalf_zero] at hmono
      linarith [p.2.1]
    · rcases eq_or_lt_of_le p.2.2 with hp1 | hp1
      · have hp_one : p = 1 := Subtype.ext hp1
        rw [hp_one, hT1, Set.Icc.coe_one]; norm_num
      · have hfl : Nat.floor ((2 : ℝ) * (p : ℝ)) = 1 :=
          Nat.floor_eq_iff (by linarith : 0 ≤ (2 : ℝ) * (p : ℝ)) |>.mpr
            ⟨by push_cast; linarith, by push_cast; linarith⟩
        have heval : empTttTransform x p = ((2 : ℝ) * (p : ℝ) - 1) * (1 / 2) := by
          rw [empTttTransform_apply, empTttReal_def]
          have hn0 : (2 : ℕ) ≠ 0 := by omega
          have hp0 : ¬ (p : ℝ) ≤ 0 := by linarith
          have hp1' : ¬ 1 ≤ (p : ℝ) := not_le.mpr hp1
          simp only [hn0, ↓reduceIte, hp0, hp1', Nat.cast_ofNat, hfl, hgrid1,
            empTttGrid_self (n := 2) (by omega) x, hsum, mul_zero, zero_add]
          ring
        rw [heval]
        linarith [p.2.2]
  have hphi_rhs : phiFunctional r (empScaledTtt x - Sμ) = 0 := phiFunctional_zero_of_nonpos r hS_le
  have hphi_lhs_pos : 0 < phiFunctional r (idC - empScaledTtt x) := by
    refine phiFunctional_pos_of_exists_pos hr ⟨⟨1 / 2, by norm_num, by norm_num⟩, ?_⟩
    rw [ContinuousMap.sub_apply, empScaledTtt_apply, hhalf_zero, mul_zero]
    change (0 : ℝ) < 1 / 2 - 0
    norm_num
  rw [hphi_rhs, mul_zero, not_le]
  exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) hphi_lhs_pos

end Papers.arxiv_2310_13339
