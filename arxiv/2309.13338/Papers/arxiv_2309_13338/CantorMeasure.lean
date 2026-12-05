module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain, Benjamin Ward, "Liminf
   approximation sets for abstract rationals", arXiv:2309.13338,
   https://arxiv.org/abs/2309.13338, DOI: https://doi.org/10.1007/s00209-025-03841-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Papers.arxiv_2309_13338.Defs

import PaperLib.MeasureTheory.Geometric.PointwiseFrostman
import Mathlib.Probability.ProductMeasure

/-!
# Cantor Tree, Infinite Product Measure, and Frostman Lower Bound Construction

Internal algebraic parameter extraction, pruned Cantor coding tree, uniform `Measure.infinitePi`
measure, and pointwise Frostman mass-distribution bound underlying the Hausdorff dimension lower
bounds in `Papers.arxiv_2309_13338.LowerBound`.

## Main declarations

- `Papers.arxiv_2309_13338.exists_tail_lower_params`: asymptotic threshold extraction for
  separation, covering, nesting, and scale-horizon bounds along a tail.
- `Papers.arxiv_2309_13338.dimH_rect_inter_liminfApproxSet_ge_of_tail`: core fixed-level Frostman
  Hausdorff dimension lower bound on an open product rectangle intersected with the nested tail.

## Source correspondence

- `liminf_approximation.tex`: Section 3.3 (lower bound of
  `\label{main}` — Cantor construction of `L_∞^S`, construction of `ν`, and Hölder exponent).
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace Papers.arxiv_2309_13338

section LowerBoundAlgebra

private lemma secondCountableTopology_of_totallyBounded_univ {X : Type*} [MetricSpace X]
    (hTB : TotallyBounded (Set.univ : Set X)) : SecondCountableTopology X := by
  have _ : TopologicalSpace.SeparableSpace X :=
    TopologicalSpace.isSeparable_univ_iff.mp hTB.isSeparable
  exact UniformSpace.secondCountable_of_separable X

private lemma exists_lt_of_forall_lt {ι : Type*} [Finite ι] [Nonempty ι] {τ : ι → ℝ} {h : ℝ}
    (hτ_gt : ∀ i, 1 < τ i) (hτ_lt : ∀ i, τ i < h) :
    ∃ h', 1 < h' ∧ h' < h ∧ ∀ i, τ i < h' := by
  classical
  have _ := Fintype.ofFinite ι
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty τ
  have hM_gt : 1 < M := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact (hτ_gt i₀).trans_le (Finset.le_sup' τ (Finset.mem_univ i₀))
  have hM_lt : M < h := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hτ_lt i
  refine ⟨(M + h) / 2, by linarith, by linarith, fun i ↦ ?_⟩
  exact (Finset.le_sup' τ (Finset.mem_univ i)).trans_lt (by linarith)

private lemma tendsto_rpow_neg_zero {b : ℕ → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hb : Tendsto b atTop atTop) :
    Tendsto (fun j ↦ (b j) ^ (-τ)) atTop (𝓝 0) := by
  have hpow : Tendsto (fun j ↦ (b j) ^ τ) atTop atTop :=
    (tendsto_rpow_atTop hτ).comp hb
  refine (tendsto_inv_atTop_zero.comp hpow).congr' ?_
  filter_upwards [hb.eventually (Filter.eventually_ge_atTop (0 : ℝ))] with j hj
  exact (Real.rpow_neg hj τ).symm

private lemma half_le_max_one_floor (L : ℝ) : L / 2 ≤ ((max 1 ⌊L⌋₊ : ℕ) : ℝ) := by
  by_cases hL : L < 2
  · have h1 : (1 : ℝ) ≤ ((max 1 ⌊L⌋₊ : ℕ) : ℝ) := by exact_mod_cast le_max_left 1 ⌊L⌋₊
    linarith
  · push Not at hL
    have hfl : L - 1 < (⌊L⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one L]
    have hle : (⌊L⌋₊ : ℝ) ≤ ((max 1 ⌊L⌋₊ : ℕ) : ℝ) := by exact_mod_cast le_max_right 1 ⌊L⌋₊
    linarith

/-- General `κ`-covering Ahlfors volume-counting lower bound and nonemptiness in a ball. -/
private lemma le_ncard_inter_ball_of_cover_openBallAhlfors {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {μ : Measure X} {δ C r₀ κ ρ r : ℝ} {P : Set X}
    (hμ : IsOpenBallAhlforsRegularWith μ δ C r₀) (x : X)
    (hκ : 0 < κ) (hρ : 0 < ρ)
    (hcov : ∀ y : X, ∃ p ∈ P, dist p y ≤ κ * ρ)
    (hlarge : 4 * κ * ρ < r) (hr₀ : r / 2 < r₀) (h2κρ₀ : 2 * κ * ρ < r₀)
    (hfin : (P ∩ Metric.ball x r).Finite) :
    1 ≤ (P ∩ Metric.ball x r).ncard ∧
      (C ^ 2)⁻¹ * (4 * κ) ^ (-δ) * (r / ρ) ^ δ ≤ ((P ∩ Metric.ball x r).ncard : ℝ) := by
  have hr_pos : 0 < r := (by positivity : (0 : ℝ) < 4 * κ * ρ).trans hlarge
  have h2κρ_pos : 0 < 2 * κ * ρ := by positivity
  have h4κ_pos : 0 < 4 * κ := by positivity
  have hne : (P ∩ Metric.ball x r).Nonempty := by
    obtain ⟨p, hpP, hpx⟩ := hcov x
    exact ⟨p, hpP, Metric.mem_ball.mpr (hpx.trans_lt (by linarith [mul_pos hκ hρ]))⟩
  refine ⟨Nat.succ_le_of_lt ((Set.ncard_pos hfin).mpr hne), ?_⟩
  set F : Finset X := hfin.toFinset
  have hball_cov : Metric.ball x (r / 2) ⊆ ⋃ p ∈ F, Metric.ball p (2 * κ * ρ) := by
    intro y hy
    obtain ⟨p, hpP, hpy⟩ := hcov y
    have hpx : dist p x < r := by
      linarith [dist_triangle p y x, Metric.mem_ball.mp hy]
    refine Set.mem_iUnion₂.mpr
      ⟨p, (Set.Finite.mem_toFinset hfin).mpr ⟨hpP, Metric.mem_ball.mpr hpx⟩,
        Metric.mem_ball.mpr ?_⟩
    rw [dist_comm]; linarith [mul_pos hκ hρ]
  have henn : ENNReal.ofReal (C⁻¹ * (r / 2) ^ δ) ≤
      (F.card : ℝ≥0∞) * ENNReal.ofReal (C * (2 * κ * ρ) ^ δ) := by
    calc ENNReal.ofReal (C⁻¹ * (r / 2) ^ δ)
        ≤ μ (Metric.ball x (r / 2)) := hμ.le_measure_ball x (half_pos hr_pos) hr₀
      _ ≤ μ (⋃ p ∈ F, Metric.ball p (2 * κ * ρ)) := measure_mono hball_cov
      _ ≤ ∑ p ∈ F, μ (Metric.ball p (2 * κ * ρ)) := measure_biUnion_finset_le F _
      _ ≤ ∑ _p ∈ F, ENNReal.ofReal (C * (2 * κ * ρ) ^ δ) :=
          Finset.sum_le_sum fun p _ ↦ hμ.measure_ball_le p h2κρ_pos h2κρ₀
      _ = (F.card : ℝ≥0∞) * ENNReal.ofReal (C * (2 * κ * ρ) ^ δ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hup_pos : 0 < C * (2 * κ * ρ) ^ δ :=
    mul_pos hμ.C_pos (Real.rpow_pos_of_pos h2κρ_pos δ)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg F.card)] at henn
  have hreal : C⁻¹ * (r / 2) ^ δ ≤ (F.card : ℝ) * (C * (2 * κ * ρ) ^ δ) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg F.card) hup_pos.le)).mp henn
  rw [Set.ncard_eq_toFinset_card _ hfin]
  refine le_trans (le_of_eq ?_) ((div_le_iff₀ hup_pos).mpr hreal)
  have hpow : (r / 2) ^ δ / (2 * κ * ρ) ^ δ = (4 * κ) ^ (-δ) * (r / ρ) ^ δ := by
    have h2κ : (2 * κ * ρ) ^ δ = (2 : ℝ) ^ δ * κ ^ δ * ρ ^ δ := by
      rw [Real.mul_rpow (by positivity) hρ.le, Real.mul_rpow zero_le_two hκ.le]
    have h4κ_eq : (4 * κ) ^ (-δ) = ((2 : ℝ) ^ δ * (2 : ℝ) ^ δ * κ ^ δ)⁻¹ := by
      rw [Real.rpow_neg h4κ_pos.le, show (4 : ℝ) * κ = 2 * 2 * κ by ring,
        Real.mul_rpow (by positivity) hκ.le, Real.mul_rpow zero_le_two zero_le_two]
    rw [Real.div_rpow hr_pos.le zero_le_two, h2κ, Real.div_rpow hr_pos.le hρ.le, h4κ_eq]
    field_simp [(Real.rpow_pos_of_pos zero_lt_two δ).ne', (Real.rpow_pos_of_pos hκ δ).ne',
      (Real.rpow_pos_of_pos hρ δ).ne']
  rw [mul_div_mul_comm, hpow]
  field_simp [hμ.C_pos.ne']

/-- Telescoping identity for inverse cylinder masses along `Finset.range k`. -/
private lemma prod_range_rpow_telescope_inv {ι : Type*} [Fintype ι] {b : ℕ → ℝ} {δ τ : ι → ℝ}
    (hb_pos : ∀ k, 0 < b k) (k : ℕ) :
    (b 0) ^ (-(∑ i, δ i)) *
      (∏ l ∈ Finset.range k, (b (l + 1)) ^ (-(∑ i, δ i)) * (b l) ^ (∑ i, τ i * δ i)) =
    (b k) ^ (-(∑ i, δ i)) * ∏ l ∈ Finset.range k, (b l) ^ (∑ i, (τ i - 1) * δ i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hcomb : (b k) ^ (-(∑ i, δ i)) * (b k) ^ (∑ i, τ i * δ i) =
        (b k) ^ (∑ i, (τ i - 1) * δ i) := by
      rw [← Real.rpow_add (hb_pos k)]
      congr 1
      have hsub : ∑ i, (τ i - 1) * δ i = (∑ i, τ i * δ i) - ∑ i, δ i := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    have h1 : (b 0) ^ (-(∑ i, δ i)) *
        ((∏ l ∈ Finset.range k, (b (l + 1)) ^ (-(∑ i, δ i)) * (b l) ^ (∑ i, τ i * δ i)) *
          ((b (k + 1)) ^ (-(∑ i, δ i)) * (b k) ^ (∑ i, τ i * δ i))) =
        ((b 0) ^ (-(∑ i, δ i)) *
          ∏ l ∈ Finset.range k, (b (l + 1)) ^ (-(∑ i, δ i)) * (b l) ^ (∑ i, τ i * δ i)) *
          ((b (k + 1)) ^ (-(∑ i, δ i)) * (b k) ^ (∑ i, τ i * δ i)) := by ring
    rw [h1, ih]
    calc (b k) ^ (-(∑ i, δ i)) * (∏ l ∈ Finset.range k, (b l) ^ (∑ i, (τ i - 1) * δ i)) *
          ((b (k + 1)) ^ (-(∑ i, δ i)) * (b k) ^ (∑ i, τ i * δ i))
        = (b (k + 1)) ^ (-(∑ i, δ i)) *
            ((∏ l ∈ Finset.range k, (b l) ^ (∑ i, (τ i - 1) * δ i)) *
              ((b k) ^ (-(∑ i, δ i)) * (b k) ^ (∑ i, τ i * δ i))) := by ring
      _ = (b (k + 1)) ^ (-(∑ i, δ i)) *
            ((∏ l ∈ Finset.range k, (b l) ^ (∑ i, (τ i - 1) * δ i)) *
              (b k) ^ (∑ i, (τ i - 1) * δ i)) := by rw [hcomb]

/-- Exact piecewise-linear lower bound comparing `t * liminfDimFormula δ τ α` against
`(∑ i, δ i) - α * (∑ i, (τ i - 1) * δ i) + ∑ i, max 0 (t - τ i) * δ i` for all `t ≥ min_i τ i`. -/
private lemma mul_liminfDimFormula_le_add_sum_max {ι : Type*} [Fintype ι] [Nonempty ι]
    {δ τ : ι → ℝ} {α t : ℝ}
    (hδ : ∀ i, 0 ≤ δ i) (hτ : ∀ i, 1 ≤ τ i) (hα : 0 ≤ α)
    (ht : Finset.univ.inf' Finset.univ_nonempty τ ≤ t) :
    t * liminfDimFormula δ τ α ≤
      (∑ i, δ i) - α * (∑ i, (τ i - 1) * δ i) + ∑ i, max 0 (t - τ i) * δ i := by
  classical
  set D : ℝ := liminfDimFormula δ τ α
  set δ_sum : ℝ := ∑ i, δ i
  set B_sum : ℝ := ∑ i, (τ i - 1) * δ i
  set Φ : ℝ → ℝ := fun x ↦ δ_sum - α * B_sum + ∑ i, max 0 (x - τ i) * δ i
  have hΦ_at : ∀ k : ι, τ k * D ≤ Φ (τ k) := fun k ↦ by
    have hτk_pos : 0 < τ k := zero_lt_one.trans_le (hτ k)
    refine (mul_le_mul_of_nonneg_left (liminfDimFormula_le δ τ α k) hτk_pos.le).trans_eq ?_
    rw [liminfDimTerm_def]
    have hsum : ∑ j ∈ Finset.univ.filter (fun j ↦ τ j ≤ τ k), (τ k - τ j) * δ j =
        ∑ j : ι, max 0 (τ k - τ j) * δ j := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ τ j ≤ τ k)]
      have h1 : ∑ j ∈ Finset.univ.filter (fun j ↦ τ j ≤ τ k), max 0 (τ k - τ j) * δ j =
          ∑ j ∈ Finset.univ.filter (fun j ↦ τ j ≤ τ k), (τ k - τ j) * δ j :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [max_eq_right (sub_nonneg.mpr (Finset.mem_filter.mp hj).2)]
      have h2 : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ τ j ≤ τ k), max 0 (τ k - τ j) * δ j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hlt : τ k < τ j := not_le.mp (Finset.mem_filter.mp hj).2
          rw [max_eq_left (by linarith), zero_mul]
      rw [h1, h2, add_zero]
    rw [hsum]
    dsimp only [Φ, δ_sum, B_sum]
    field_simp [hτk_pos.ne']
  have hD_le_δ : D ≤ δ_sum := by
    obtain ⟨k_min, _, hk_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty τ
    have hfilt : Finset.univ.filter (fun j ↦ τ j < τ k_min) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_lt]
      rw [← hk_min]
      exact Finset.inf'_le τ (Finset.mem_univ j)
    have hB_nn : 0 ≤ B_sum :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hτ i)) (hδ i)
    have hδ_nn : 0 ≤ δ_sum := Finset.sum_nonneg fun i _ ↦ hδ i
    have hterm : liminfDimTerm δ τ α k_min = (1 / τ k_min) * (δ_sum - α * B_sum) := by
      rw [liminfDimTerm_eq_lt, hfilt, Finset.sum_empty, add_zero]
    have hτ_pos : 0 < τ k_min := zero_lt_one.trans_le (hτ k_min)
    refine (liminfDimFormula_le δ τ α k_min).trans ?_
    rw [hterm]
    by_cases hneg : δ_sum - α * B_sum ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg).trans hδ_nn
    · push Not at hneg
      exact (mul_le_of_le_one_left hneg.le ((div_le_one hτ_pos).mpr (hτ k_min))).trans
        (by nlinarith)
  set Sle : Finset ι := Finset.univ.filter (fun i ↦ τ i ≤ t)
  set Sgt : Finset ι := Finset.univ.filter (fun i ↦ t < τ i)
  have hSle_ne : Sle.Nonempty := by
    obtain ⟨i_min, _, hi_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty τ
    exact ⟨i_min, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_min.symm.trans_le ht⟩⟩
  by_cases hSgt_ne : Sgt.Nonempty
  · obtain ⟨u, hu_mem, hu_max⟩ := Finset.exists_mem_eq_sup' hSle_ne τ
    obtain ⟨v, hv_mem, hv_min⟩ := Finset.exists_mem_eq_inf' hSgt_ne τ
    have hu_le : τ u ≤ t := (Finset.mem_filter.mp hu_mem).2
    have hv_gt : t < τ v := (Finset.mem_filter.mp hv_mem).2
    have hΦ_aff : ∀ x, τ u ≤ x → x ≤ τ v →
        Φ x = (δ_sum - α * B_sum - ∑ i ∈ Sle, τ i * δ i) + (∑ i ∈ Sle, δ i) * x :=
      fun x hux hxv ↦ by
        have hsplit : ∑ i : ι, max 0 (x - τ i) * δ i =
            (∑ i ∈ Sle, max 0 (x - τ i) * δ i) + ∑ i ∈ Sgt, max 0 (x - τ i) * δ i := by
          have hcompl : Sgt = Finset.univ.filter (fun i ↦ ¬ τ i ≤ t) := by
            ext i; simp [Sgt, not_le]
          rw [hcompl]
          exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ τ i ≤ t) _).symm
        have h1 : ∑ i ∈ Sle, max 0 (x - τ i) * δ i =
            (∑ i ∈ Sle, δ i) * x - ∑ i ∈ Sle, τ i * δ i := by
          calc ∑ i ∈ Sle, max 0 (x - τ i) * δ i
              = ∑ i ∈ Sle, (δ i * x - τ i * δ i) := Finset.sum_congr rfl fun i hi ↦ by
                  have hi_le : τ i ≤ τ u := (Finset.le_sup' τ hi).trans_eq hu_max
                  rw [max_eq_right (by linarith)]; ring
            _ = (∑ i ∈ Sle, δ i * x) - ∑ i ∈ Sle, τ i * δ i := by rw [Finset.sum_sub_distrib]
            _ = (∑ i ∈ Sle, δ i) * x - ∑ i ∈ Sle, τ i * δ i := by rw [Finset.sum_mul]
        have h2 : ∑ i ∈ Sgt, max 0 (x - τ i) * δ i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            have hi_ge : τ v ≤ τ i := hv_min.symm.trans_le (Finset.inf'_le τ hi)
            rw [max_eq_left (by linarith), zero_mul]
        simp only [Φ]; rw [hsplit, h1, h2]; ring
    set lam : ℝ := (τ v - t) / (τ v - τ u)
    have hden_pos : 0 < τ v - τ u := by linarith
    have hlam_nn : 0 ≤ lam := div_nonneg (by linarith) hden_pos.le
    have h1lam_nn : 0 ≤ 1 - lam := by
      have h1 : 1 - lam = (t - τ u) / (τ v - τ u) := by
        simp only [lam]; field_simp [hden_pos.ne']; ring
      rw [h1]; exact div_nonneg (by linarith) hden_pos.le
    have ht_eq : t = lam * τ u + (1 - lam) * τ v := by
      simp only [lam]; field_simp [hden_pos.ne']; ring
    have hΦ_conv : Φ t = lam * Φ (τ u) + (1 - lam) * Φ (τ v) := by
      rw [hΦ_aff t hu_le hv_gt.le, hΦ_aff (τ u) le_rfl (hu_le.trans hv_gt.le),
        hΦ_aff (τ v) (hu_le.trans hv_gt.le) le_rfl, ht_eq]
      ring
    change t * D ≤ Φ t
    rw [hΦ_conv]
    calc t * D = lam * (τ u * D) + (1 - lam) * (τ v * D) := by rw [ht_eq]; ring
      _ ≤ lam * Φ (τ u) + (1 - lam) * Φ (τ v) :=
          add_le_add (mul_le_mul_of_nonneg_left (hΦ_at u) hlam_nn)
            (mul_le_mul_of_nonneg_left (hΦ_at v) h1lam_nn)
  · have hall_le : ∀ i, τ i ≤ t := fun i ↦ by
      by_contra hlt
      exact hSgt_ne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hlt⟩⟩
    obtain ⟨k_max, _, hk_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty τ
    have hΦ_diff : Φ t = Φ (τ k_max) + (t - τ k_max) * δ_sum := by
      have h1 : ∑ i : ι, max 0 (t - τ i) * δ i =
          (∑ i : ι, max 0 (τ k_max - τ i) * δ i) + (t - τ k_max) * δ_sum := by
        have hsum_t : ∑ i : ι, max 0 (t - τ i) * δ i = ∑ i : ι, (t - τ i) * δ i :=
          Finset.sum_congr rfl fun i _ ↦ by rw [max_eq_right (sub_nonneg.mpr (hall_le i))]
        have hsum_k : ∑ i : ι, max 0 (τ k_max - τ i) * δ i = ∑ i : ι, (τ k_max - τ i) * δ i :=
          Finset.sum_congr rfl fun i _ ↦ by
            have hik : τ i ≤ τ k_max := (Finset.le_sup' τ (Finset.mem_univ i)).trans_eq hk_max
            rw [max_eq_right (sub_nonneg.mpr hik)]
        rw [hsum_t, hsum_k, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      simp only [Φ]; linarith
    change t * D ≤ Φ t
    rw [hΦ_diff]
    have hmul_le : (t - τ k_max) * D ≤ (t - τ k_max) * δ_sum :=
      mul_le_mul_of_nonneg_left hD_le_δ (sub_nonneg.mpr (hall_le k_max))
    linarith [hΦ_at k_max]

/-- Exponent comparison in Subcase 1 (`(b m) ^ (-τ_min) ≤ r`). -/
private lemma subcase1_cylMass_le_rpow {b : ℕ → ℝ} {C_root K_low' δ_sum B_sum τ_min d s α ε r : ℝ}
    {m : ℕ} (hbm_one : 1 < b m) (hb_pos : ∀ l, 0 < b l)
    (hC_pos : 0 < C_root) (hK_ge : 1 ≤ K_low') (hB_nn : 0 ≤ B_sum) (hs_nn : 0 ≤ s)
    (hr_ge : (b m) ^ (-τ_min) ≤ r)
    (hd_le : τ_min * d ≤ δ_sum - α * B_sum)
    (hε_gap : 4 * ε ≤ τ_min * (d - s)) (hε_pos : 0 < ε)
    (hα_m : cumLogRatio b m ≤ α + ε / (B_sum + 1))
    (hlogC_m : Real.log C_root / Real.log (b m) ≤ ε)
    (hK_m : ((m : ℝ) / Real.log (b m)) * Real.log K_low' ≤ ε) :
    C_root * K_low' ^ m * (b m) ^ (-δ_sum) * (∏ l ∈ Finset.range m, (b l) ^ B_sum) ≤ r ^ s := by
  have hbm_pos : 0 < b m := zero_lt_one.trans hbm_one
  have hlogm_pos : 0 < Real.log (b m) := Real.log_pos hbm_one
  have hK_pos : 0 < K_low' := zero_lt_one.trans_le hK_ge
  have hprod_eq : ∏ l ∈ Finset.range m, (b l) ^ B_sum =
      Real.exp (B_sum * ∑ l ∈ Finset.range m, Real.log (b l)) := by
    rw [Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun l _ ↦ by rw [Real.rpow_def_of_pos (hb_pos l), mul_comm]
  have hrew : C_root * K_low' ^ m * (b m) ^ (-δ_sum) * (∏ l ∈ Finset.range m, (b l) ^ B_sum) =
      Real.exp (Real.log (b m) *
        (Real.log C_root / Real.log (b m) + ((m : ℝ) / Real.log (b m)) * Real.log K_low' -
          δ_sum + B_sum * cumLogRatio b m)) := by
    rw [hprod_eq, cumLogRatio_def]
    conv_lhs => rw [← Real.exp_log hC_pos]
    rw [← Real.rpow_natCast K_low' m, Real.rpow_def_of_pos hK_pos, Real.rpow_def_of_pos hbm_pos,
      ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; field_simp [hlogm_pos.ne']; ring
  have hB_eps : B_sum * (ε / (B_sum + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  have hB_est : B_sum * cumLogRatio b m ≤ α * B_sum + ε := by
    linarith [mul_le_mul_of_nonneg_left hα_m hB_nn]
  have hexp_le : Real.log C_root / Real.log (b m) + ((m : ℝ) / Real.log (b m)) * Real.log K_low' -
      δ_sum + B_sum * cumLogRatio b m ≤ -(τ_min * s) := by nlinarith
  have hpow_eq : Real.exp (Real.log (b m) * (-(τ_min * s))) = ((b m) ^ (-τ_min)) ^ s := by
    rw [← Real.rpow_def_of_pos hbm_pos, ← Real.rpow_mul hbm_pos.le, neg_mul]
  rw [hrew]
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hexp_le hlogm_pos.le)).trans
    (hpow_eq.trans_le (Real.rpow_le_rpow (Real.rpow_nonneg hbm_pos.le _) hr_ge hs_nn))

/-- Exponent comparison in Subcase 2 (`r < (b m) ^ (-τ_min)`). -/
private lemma subcase2_ball_mass_le_rpow {ι : Type*} [Fintype ι] [Nonempty ι]
    {b : ℕ → ℝ} {δ τ : ι → ℝ} {C_root K_up K_low' s α ε r : ℝ} {m : ℕ}
    (hδ : ∀ i, 0 ≤ δ i) (hτ : ∀ i, 1 ≤ τ i) (hα_nn : 0 ≤ α)
    (hbm_one : 1 < b m) (hb_pos : ∀ l, 0 < b l)
    (hC_pos : 0 < C_root) (hKup_pos : 0 < K_up) (hK_ge : 1 ≤ K_low')
    (hr_pos : 0 < r) (hr_lt : r < (b m) ^ (-Finset.univ.inf' Finset.univ_nonempty τ))
    (hε_pos : 0 < ε)
    (hε_gap : 4 * ε ≤ Finset.univ.inf' Finset.univ_nonempty τ * (liminfDimFormula δ τ α - s))
    (hs_lt : s < liminfDimFormula δ τ α)
    (hα_m : cumLogRatio b m ≤ α + ε / ((∑ i, (τ i - 1) * δ i) + 1))
    (hlogC_m : Real.log (C_root * K_up) / Real.log (b m) ≤ ε)
    (hK_m : (((m + 1 : ℕ) : ℝ) / Real.log (b m)) * Real.log K_low' ≤ ε) :
    (C_root * K_up) * K_low' ^ (m + 1) *
      (b m) ^ (-(∑ i, max (-Real.log r / Real.log (b m)) (τ i) * δ i)) *
      (∏ l ∈ Finset.range (m + 1), (b l) ^ (∑ i, (τ i - 1) * δ i)) ≤ r ^ s := by
  have hbm_pos : 0 < b m := zero_lt_one.trans hbm_one
  have hlogm_pos : 0 < Real.log (b m) := Real.log_pos hbm_one
  have hK_pos : 0 < K_low' := zero_lt_one.trans_le hK_ge
  set τ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty τ
  set B_sum : ℝ := ∑ i, (τ i - 1) * δ i
  set t : ℝ := -Real.log r / Real.log (b m)
  have hB_nn : 0 ≤ B_sum :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hτ i)) (hδ i)
  have ht_gt : τ_min < t := by
    have hlog_lt := Real.log_lt_log hr_pos hr_lt
    rw [Real.log_rpow hbm_pos] at hlog_lt
    rw [lt_div_iff₀ hlogm_pos]; linarith
  have hr_eq : (b m) ^ (-t) = r := by
    rw [Real.rpow_def_of_pos hbm_pos]
    have hexp : Real.log (b m) * (-t) = Real.log r := by
      simp only [t]; field_simp [hlogm_pos.ne']
    rw [hexp, Real.exp_log hr_pos]
  have hprod_eq : ∏ l ∈ Finset.range (m + 1), (b l) ^ B_sum =
      (b m) ^ B_sum * Real.exp (B_sum * ∑ l ∈ Finset.range m, Real.log (b l)) := by
    rw [Finset.prod_range_succ, mul_comm]
    congr 1
    rw [Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun l _ ↦ by rw [Real.rpow_def_of_pos (hb_pos l), mul_comm]
  have hrew : (C_root * K_up) * K_low' ^ (m + 1) * (b m) ^ (-(∑ i, max t (τ i) * δ i)) *
      (∏ l ∈ Finset.range (m + 1), (b l) ^ B_sum) =
      Real.exp (Real.log (b m) *
        (Real.log (C_root * K_up) / Real.log (b m) +
          (((m + 1 : ℕ) : ℝ) / Real.log (b m)) * Real.log K_low' -
          (∑ i, max t (τ i) * δ i) + B_sum + B_sum * cumLogRatio b m)) := by
    rw [hprod_eq, cumLogRatio_def]
    conv_lhs => rw [← Real.exp_log (mul_pos hC_pos hKup_pos)]
    rw [← Real.rpow_natCast K_low' (m + 1), Real.rpow_def_of_pos hK_pos,
      Real.rpow_def_of_pos hbm_pos, Real.rpow_def_of_pos hbm_pos]
    simp only [← Real.exp_add]
    congr 1; field_simp [hlogm_pos.ne']; ring
  have hB_eps : B_sum * (ε / (B_sum + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  have hB_est : B_sum * cumLogRatio b m ≤ α * B_sum + ε := by
    linarith [mul_le_mul_of_nonneg_left hα_m hB_nn]
  have hmax_id : (∑ i, max t (τ i) * δ i) - B_sum =
      (∑ i, δ i) + ∑ i, max 0 (t - τ i) * δ i := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases le_total t (τ i) with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have hdim_le := mul_liminfDimFormula_le_add_sum_max hδ hτ hα_nn ht_gt.le
  have ht_gap : 4 * ε < t * (liminfDimFormula δ τ α - s) :=
    hε_gap.trans_lt (mul_lt_mul_of_pos_right ht_gt (sub_pos.mpr hs_lt))
  have hexp_le : Real.log (C_root * K_up) / Real.log (b m) +
      (((m + 1 : ℕ) : ℝ) / Real.log (b m)) * Real.log K_low' -
      (∑ i, max t (τ i) * δ i) + B_sum + B_sum * cumLogRatio b m ≤ -(t * s) := by linarith
  have hpow_eq : Real.exp (Real.log (b m) * (-(t * s))) = r ^ s := by
    rw [← Real.rpow_def_of_pos hbm_pos, ← hr_eq, ← Real.rpow_mul hbm_pos.le, neg_mul]
  rw [hrew]
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hexp_le hlogm_pos.le)).trans_eq hpow_eq

/-- Extracts an asymptotic threshold `j₀` and intermediate growth ratio `h'` satisfying all
separation, covering, nesting, and scale-horizon inequalities for every `m ≥ j₀`. -/
theorem exists_tail_lower_params {ι 𝒩 : Type*} [Fintype ι] [Nonempty ι]
    {F : ι → Type*} [∀ i, PseudoMetricSpace (F i)]
    {r₀ : ι → ℝ} (hr₀_pos : ∀ i, 0 < r₀ i)
    {β : 𝒩 → ℝ} {P : ∀ i, 𝒩 → Set (F i)} {S : ℕ → 𝒩} {τ : ι → ℝ} {h κ : ℝ}
    (hβ_one : ∀ᶠ j in atTop, 1 < β (S j))
    (hP_cov : ∀ᶠ j in atTop, ∀ i,
      Metric.IsSeparatedBy (β (S j))⁻¹ (P i (S j)) ∧
        ∀ x : F i, ∃ p ∈ P i (S j), dist p x ≤ κ * (β (S j))⁻¹)
    (hτ_gt : ∀ i, 1 < τ i) (hτ_lt : ∀ i, τ i < h)
    (hgrowth : ∀ h' < h, 1 < h' → ∀ᶠ j in atTop, h' ≤ growthRatio (β ∘ S) j) :
    ∃ h' : ℝ, 1 < h' ∧ h' < h ∧ (∀ i, τ i < h') ∧
      ∃ j₀ : ℕ, ∀ m ≥ j₀,
        1 < β (S m) ∧ h' ≤ growthRatio (β ∘ S) m ∧
        (∀ i, Metric.IsSeparatedBy (β (S m))⁻¹ (P i (S m)) ∧
          ∀ x : F i, ∃ p ∈ P i (S m), dist p x ≤ κ * (β (S m))⁻¹) ∧
        (∀ i, (β (S (m + 1))) ^ (-τ i) < (1 / 4) * (β (S m)) ^ (-τ i)) ∧
        (∀ i, (β (S m)) ^ (-τ i) < (1 / 4) * (β (S m))⁻¹) ∧
        (∀ i, max 1 (4 * κ) * (β (S (m + 1)))⁻¹ < (1 / 2) * (β (S m)) ^ (-τ i)) ∧
        (∀ i, 8 * (β (S m)) ^ (-Finset.univ.inf' Finset.univ_nonempty τ) < r₀ i) ∧
        (∀ i, 2 * κ * (β (S (m + 1)))⁻¹ < r₀ i) := by
  obtain ⟨h', hh'_one, hh'_lt, hτ_lt_h'⟩ := exists_lt_of_forall_lt hτ_gt hτ_lt
  have hevt_grow : ∀ᶠ m in atTop, 1 < β (S m) ∧ h' ≤ growthRatio (β ∘ S) m :=
    hβ_one.and (hgrowth h' hh'_lt hh'_one)
  have hβ_atTop : Tendsto (β ∘ S) atTop atTop :=
    tendsto_atTop_of_eventually_growthRatio_ge hh'_one hevt_grow
  have hevt_succ_one : ∀ᶠ m in atTop, 1 < β (S (m + 1)) :=
    (tendsto_add_atTop_nat 1).eventually hβ_one
  have hevt_pow : ∀ᶠ m in atTop, (β (S m)) ^ h' ≤ β (S (m + 1)) := by
    filter_upwards [hevt_grow, hevt_succ_one] with m ⟨hm1, hgr⟩ hm2
    have hmul : h' * Real.log (β (S m)) ≤ Real.log (β (S (m + 1))) :=
      (le_div_iff₀ (Real.log_pos hm1)).mp
        (by simpa only [growthRatio_def, Function.comp_apply] using hgr)
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hm1), ← Real.exp_log (zero_lt_one.trans hm2)]
    exact Real.exp_le_exp.mpr (by linarith)
  have hevt_shrink :
      ∀ᶠ m in atTop, ∀ i, (β (S (m + 1))) ^ (-τ i) < (1 / 4) * (β (S m)) ^ (-τ i) := by
    refine Filter.eventually_all.mpr fun i ↦ ?_
    have hpos : 0 < (h' - 1) * τ i := mul_pos (sub_pos.mpr hh'_one) (zero_lt_one.trans (hτ_gt i))
    have htend := (tendsto_order.mp (tendsto_rpow_neg_zero hpos hβ_atTop)).2 (1 / 4) (by norm_num)
    filter_upwards [hevt_grow, hevt_succ_one, hevt_pow, htend] with m ⟨hm1, _⟩ hm2 hpow hlt
    have hm1_pos : 0 < β (S m) := zero_lt_one.trans hm1
    have hstep1 : (β (S (m + 1))) ^ (-τ i) ≤ ((β (S m)) ^ h') ^ (-τ i) := by
      rw [Real.rpow_neg (zero_lt_one.trans hm2).le,
        Real.rpow_neg (Real.rpow_nonneg hm1_pos.le h')]
      exact inv_anti₀ (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hm1_pos h') _)
        (Real.rpow_le_rpow (Real.rpow_nonneg hm1_pos.le h') hpow (zero_lt_one.trans (hτ_gt i)).le)
    have hstep2 : ((β (S m)) ^ h') ^ (-τ i) =
        (β (S m)) ^ (-((h' - 1) * τ i)) * (β (S m)) ^ (-τ i) := by
      rw [← Real.rpow_mul hm1_pos.le, ← Real.rpow_add hm1_pos]; congr 1; ring
    rw [hstep2] at hstep1
    exact hstep1.trans_lt (mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos hm1_pos (-τ i)))
  have hevt_sep : ∀ᶠ m in atTop, ∀ i, (β (S m)) ^ (-τ i) < (1 / 4) * (β (S m))⁻¹ := by
    refine Filter.eventually_all.mpr fun i ↦ ?_
    have htend := (tendsto_order.mp
      (tendsto_rpow_neg_zero (sub_pos.mpr (hτ_gt i)) hβ_atTop)).2 (1 / 4) (by norm_num)
    filter_upwards [hevt_grow, htend] with m ⟨hm1, _⟩ hlt
    have hm1_pos : 0 < β (S m) := zero_lt_one.trans hm1
    have hfac : (β (S m)) ^ (-τ i) = (β (S m)) ^ (-(τ i - 1)) * (β (S m))⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hm1_pos]; congr 1; ring
    rw [hfac]
    exact mul_lt_mul_of_pos_right hlt (inv_pos.mpr hm1_pos)
  have hevt_cov_rad : ∀ᶠ m in atTop,
      ∀ i, max 1 (4 * κ) * (β (S (m + 1)))⁻¹ < (1 / 2) * (β (S m)) ^ (-τ i) := by
    refine Filter.eventually_all.mpr fun i ↦ ?_
    have hM_pos : 0 < max (1 : ℝ) (4 * κ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have htend := (tendsto_order.mp
      (tendsto_rpow_neg_zero (sub_pos.mpr (hτ_lt_h' i)) hβ_atTop)).2
        (1 / (2 * max 1 (4 * κ))) (by positivity)
    filter_upwards [hevt_grow, hevt_pow, htend] with m ⟨hm1, _⟩ hpow hlt
    have hm1_pos : 0 < β (S m) := zero_lt_one.trans hm1
    have hinv : (β (S (m + 1)))⁻¹ ≤ (β (S m)) ^ (-h') := by
      rw [Real.rpow_neg hm1_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hm1_pos h') hpow
    have hfac : (β (S m)) ^ (-h') = (β (S m)) ^ (-(h' - τ i)) * (β (S m)) ^ (-τ i) := by
      rw [← Real.rpow_add hm1_pos]; congr 1; ring
    have hlt2 : max 1 (4 * κ) * (β (S m)) ^ (-(h' - τ i)) < 1 / 2 :=
      (mul_lt_mul_of_pos_left hlt hM_pos).trans_eq (by field_simp [hM_pos.ne'])
    calc max 1 (4 * κ) * (β (S (m + 1)))⁻¹
        ≤ max 1 (4 * κ) * ((β (S m)) ^ (-(h' - τ i)) * (β (S m)) ^ (-τ i)) := by
          rw [← hfac]; exact mul_le_mul_of_nonneg_left hinv hM_pos.le
      _ = (max 1 (4 * κ) * (β (S m)) ^ (-(h' - τ i))) * (β (S m)) ^ (-τ i) := by ring
      _ < (1 / 2) * (β (S m)) ^ (-τ i) :=
          mul_lt_mul_of_pos_right hlt2 (Real.rpow_pos_of_pos hm1_pos (-τ i))
  set τ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty τ
  have hτ_min_pos : 0 < τ_min := by
    obtain ⟨i_min, _, hi_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty τ
    rw [show τ_min = τ i_min from hi_min]
    exact zero_lt_one.trans (hτ_gt i_min)
  have hevt_hor1 : ∀ᶠ m in atTop, ∀ i, 8 * (β (S m)) ^ (-τ_min) < r₀ i := by
    refine Filter.eventually_all.mpr fun i ↦ ?_
    have htend : Tendsto (fun m ↦ 8 * (β (S m)) ^ (-τ_min)) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using
        (tendsto_rpow_neg_zero hτ_min_pos hβ_atTop).const_mul 8
    exact (tendsto_order.mp htend).2 (r₀ i) (hr₀_pos i)
  have hevt_hor2 : ∀ᶠ m in atTop, ∀ i, 2 * κ * (β (S (m + 1)))⁻¹ < r₀ i := by
    refine Filter.eventually_all.mpr fun i ↦ ?_
    have htend : Tendsto (fun m ↦ 2 * κ * (β (S (m + 1)))⁻¹) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m ↦ (β (S (m + 1)))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (hβ_atTop.comp (tendsto_add_atTop_nat 1))
      simpa only [mul_zero] using h1.const_mul (2 * κ)
    exact (tendsto_order.mp htend).2 (r₀ i) (hr₀_pos i)
  obtain ⟨j₀, hj₀⟩ := Filter.eventually_atTop.mp (hevt_grow.and (hP_cov.and
    (hevt_shrink.and (hevt_sep.and (hevt_cov_rad.and (hevt_hor1.and hevt_hor2))))))
  refine ⟨h', hh'_one, hh'_lt, hτ_lt_h', j₀, fun m hm ↦ ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, h4, h5, h6, h7, h8⟩ := hj₀ m hm
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

end LowerBoundAlgebra

section CantorConstruction

/-- Constructs the Cantor tree nodes and limit coding map `φ` on `∀ k, ∀ i, Fin (M k i)` with
nesting, measurability, inclusion, and prefix-separation properties. -/
private lemma exists_cantor_coding {ι : Type*} [Fintype ι]
    {F : ι → Type*} [∀ i, MetricSpace (F i)] [∀ i, CompleteSpace (F i)]
    [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)]
    {b : ℕ → ℝ} {P' : ∀ i, ℕ → Set (F i)} {τ : ι → ℝ}
    {M : ℕ → ι → ℕ} (childCoord : ∀ k i, F i → Fin (M k i) → F i)
    (p₀ : ∀ i, F i) (hp₀ : ∀ i, p₀ i ∈ P' i 0)
    (hb_one : ∀ k, 1 < b k) (hb_mono : Monotone b)
    (hP_sep : ∀ k i, Metric.IsSeparatedBy (b k)⁻¹ (P' i k))
    (hchild_inj : ∀ k i p, Function.Injective (childCoord k i p))
    (hchild_mem : ∀ k i p a,
      childCoord k i p a ∈ P' i (k + 1) ∧ dist (childCoord k i p a) p < (1 / 2) * (b k) ^ (-τ i))
    (hshrink : ∀ k i, (b (k + 1)) ^ (-τ i) < (1 / 4) * (b k) ^ (-τ i))
    (hsep_rad : ∀ k i, (b k) ^ (-τ i) < (1 / 4) * (b k)⁻¹) :
    ∃ (node : ℕ → (∀ k, ∀ i, Fin (M k i)) → ∀ i, F i)
      (φ : (∀ k, ∀ i, Fin (M k i)) → ∀ i, F i),
      (∀ k ω i, node (k + 1) ω i = childCoord k i (node k ω i) (ω k i)) ∧
      (∀ k ω ω', (∀ l < k, ω' l = ω l) → node k ω' = node k ω) ∧
      (∀ ω k i, dist (φ ω i) (node k ω i) ≤ (2 / 3) * (b k) ^ (-τ i)) ∧
      Measurable φ ∧
      (Set.range φ ⊆
        (Set.univ.pi fun i ↦ Metric.ball (p₀ i) ((b 0) ^ (-τ i))) ∩
          ⋂ k : ℕ, Set.univ.pi fun i ↦ ⋃ p ∈ P' i k, Metric.ball p ((b k) ^ (-τ i))) ∧
      (∀ ω ω' m, dist (φ ω') (φ ω) < (1 / 2) * (b m)⁻¹ → ∀ l < m, ω' l = ω l) := by
  classical
  let Ω := ∀ k : ℕ, ∀ i : ι, Fin (M k i)
  let node : ℕ → Ω → ∀ i, F i := fun k ω ↦
    Nat.rec p₀ (fun m prev i ↦ childCoord m i (prev i) (ω m i)) k
  have hnode_zero : ∀ ω, node 0 ω = p₀ := fun _ ↦ rfl
  have hnode_succ : ∀ k ω i, node (k + 1) ω i = childCoord k i (node k ω i) (ω k i) :=
    fun _ _ _ ↦ rfl
  have hnode_mem : ∀ k ω i, node k ω i ∈ P' i k := fun k ω i ↦ by
    cases k with
    | zero => exact hp₀ i
    | succ k => exact (hchild_mem k i (node k ω i) (ω k i)).1
  have hrad_decay : ∀ k n i, (b (k + n)) ^ (-τ i) ≤ (1 / 4 : ℝ) ^ n * (b k) ^ (-τ i) :=
    fun k n i ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        calc (b (k + (n + 1))) ^ (-τ i)
            ≤ (1 / 4) * (b (k + n)) ^ (-τ i) := (hshrink (k + n) i).le
          _ ≤ (1 / 4) * ((1 / 4 : ℝ) ^ n * (b k) ^ (-τ i)) :=
              mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = (1 / 4 : ℝ) ^ (n + 1) * (b k) ^ (-τ i) := by rw [pow_succ', mul_assoc]
  have hdist_add : ∀ ω k n i,
      dist (node (k + n) ω i) (node k ω i) ≤
        (2 / 3) * (1 - (1 / 4 : ℝ) ^ n) * (b k) ^ (-τ i) := fun ω k n i ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      change dist (node (k + n + 1) ω i) (node k ω i) ≤ _
      have hstep : dist (node (k + n + 1) ω i) (node (k + n) ω i) <
          (1 / 2) * (b (k + n)) ^ (-τ i) :=
        (hchild_mem (k + n) i (node (k + n) ω i) (ω (k + n) i)).2
      have htri := dist_triangle (node (k + n + 1) ω i) (node (k + n) ω i) (node k ω i)
      have hdec := mul_le_mul_of_nonneg_left (hrad_decay k n i) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have halg : (2 / 3) * (1 - (1 / 4 : ℝ) ^ n) * (b k) ^ (-τ i) +
          (1 / 2) * ((1 / 4 : ℝ) ^ n * (b k) ^ (-τ i)) =
          (2 / 3) * (1 - (1 / 4 : ℝ) ^ (n + 1)) * (b k) ^ (-τ i) := by rw [pow_succ]; ring
      linarith
  have hdist_le : ∀ ω k m i, k ≤ m →
      dist (node m ω i) (node k ω i) ≤ (2 / 3) * (b k) ^ (-τ i) := fun ω k m i hkm ↦ by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hkm
    have hr_pos : 0 < (b k) ^ (-τ i) := Real.rpow_pos_of_pos (zero_lt_one.trans (hb_one k)) _
    have hpow_nn : 0 ≤ (1 / 4 : ℝ) ^ n := by positivity
    exact (hdist_add ω k n i).trans (by nlinarith)
  have hcauchy : ∀ ω i, CauchySeq (fun m ↦ node m ω i) := fun ω i ↦ by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hr_tend : Tendsto (fun k ↦ (4 / 3) * (b k) ^ (-τ i)) atTop (𝓝 0) := by
      have hpow_tend : Tendsto (fun k ↦ (4 / 3) * ((1 / 4 : ℝ) ^ k * (b 0) ^ (-τ i)))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ ↦ (1 / 4 : ℝ) ^ k) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        simpa only [zero_mul, mul_zero] using (h1.mul_const ((b 0) ^ (-τ i))).const_mul (4 / 3)
      refine squeeze_zero (fun k ↦ mul_nonneg (by norm_num)
          (Real.rpow_nonneg (zero_lt_one.trans (hb_one k)).le _))
        (fun k ↦ mul_le_mul_of_nonneg_left (by simpa only [zero_add] using hrad_decay 0 k i)
          (by norm_num)) hpow_tend
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hr_tend).2 ε hε)
    refine ⟨N, fun m₁ hm₁ m₂ hm₂ ↦ ?_⟩
    have h1 := hdist_le ω N m₁ i hm₁
    have h2 := hdist_le ω N m₂ i hm₂
    rw [dist_comm] at h2
    linarith [dist_triangle (node m₁ ω i) (node N ω i) (node m₂ ω i), hN N le_rfl]
  choose φ hφ_lim using fun ω i ↦ cauchySeq_tendsto_of_complete (hcauchy ω i)
  have hφ_dist : ∀ ω k i, dist (φ ω i) (node k ω i) ≤ (2 / 3) * (b k) ^ (-τ i) := fun ω k i ↦
    le_of_tendsto ((hφ_lim ω i).dist tendsto_const_nhds)
      (Filter.eventually_atTop.mpr ⟨k, fun m hm ↦ hdist_le ω k m i hm⟩)
  have hnode_eq_of_lt : ∀ k ω ω', (∀ l < k, ω' l = ω l) → node k ω' = node k ω := by
    intro k
    induction k with
    | zero => intro _ _ _; rfl
    | succ k ih =>
      intro ω ω' heq
      funext i
      rw [hnode_succ, hnode_succ,
        ih ω ω' (fun l hl ↦ heq l (hl.trans (Nat.lt_succ_self k))), heq k (Nat.lt_succ_self k)]
  have hnode_meas : ∀ k i, Measurable (fun ω : Ω ↦ node k ω i) := fun k i ↦ by
    have hrest_meas : Measurable (fun (ω : Ω) (j : Finset.range k) ↦ ω j.1) :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1
    let g : (∀ j : Finset.range k, ∀ i' : ι, Fin (M j.1 i')) → F i := fun pref ↦
      if h : ∃ ω : Ω, (fun j : Finset.range k ↦ ω j.1) = pref then node k (Classical.choose h) i
      else p₀ i
    have hg : (fun ω : Ω ↦ node k ω i) = g ∘ (fun (ω : Ω) (j : Finset.range k) ↦ ω j.1) := by
      funext ω
      simp only [Function.comp_apply, g]
      have hex : ∃ ω' : Ω, (fun j : Finset.range k ↦ ω' j.1) = fun j : Finset.range k ↦ ω j.1 :=
        ⟨ω, rfl⟩
      rw [dite_eq_left hex]
      have hlt : ∀ l < k, (Classical.choose hex) l = ω l := fun l hl ↦
        congrFun (Classical.choose_spec hex) ⟨l, Finset.mem_range.mpr hl⟩
      exact (congrFun (hnode_eq_of_lt k ω (Classical.choose hex) hlt) i).symm
    rw [hg]
    exact (measurable_of_countable g).comp hrest_meas
  have hφ_meas : Measurable φ := measurable_pi_iff.mpr fun i ↦
    measurable_of_tendsto_metrizable (fun k ↦ hnode_meas k i)
      (tendsto_pi_nhds.mpr fun ω ↦ hφ_lim ω i)
  refine ⟨node, φ, hnode_succ, hnode_eq_of_lt, hφ_dist, hφ_meas, ?_, ?_⟩
  · rintro _ ⟨ω, rfl⟩
    refine ⟨fun i _ ↦ Metric.mem_ball.mpr ?_, Set.mem_iInter.mpr fun k i _ ↦ ?_⟩
    · have hr0 : 0 < (b 0) ^ (-τ i) := Real.rpow_pos_of_pos (zero_lt_one.trans (hb_one 0)) _
      exact (hφ_dist ω 0 i).trans_lt (by linarith)
    · have hrk : 0 < (b k) ^ (-τ i) := Real.rpow_pos_of_pos (zero_lt_one.trans (hb_one k)) _
      exact Set.mem_iUnion₂.mpr ⟨node k ω i, hnode_mem k ω i,
        Metric.mem_ball.mpr ((hφ_dist ω k i).trans_lt (by linarith))⟩
  · intro ω ω' m hdist
    by_contra hnot
    push Not at hnot
    have hex : ∃ l, ω' l ≠ ω l := let ⟨l, _, hne⟩ := hnot; ⟨l, hne⟩
    set l : ℕ := Nat.find hex
    have hl_ne : ω' l ≠ ω l := Nat.find_spec hex
    have hl_lt : l < m := by
      obtain ⟨l₀, hl₀_lt, hl₀_ne⟩ := hnot
      exact (Nat.find_min' hex hl₀_ne).trans_lt hl₀_lt
    have hnode_eq : node l ω' = node l ω :=
      hnode_eq_of_lt l ω ω' fun j hj ↦ by by_contra hne; exact Nat.find_min hex hj hne
    have hcoord_ne : ∃ i, ω' l i ≠ ω l i := by
      by_contra hall; push Not at hall; exact hl_ne (funext hall)
    obtain ⟨i, hi_ne⟩ := hcoord_ne
    have hchild_ne : node (l + 1) ω' i ≠ node (l + 1) ω i := by
      rw [hnode_succ, hnode_succ, hnode_eq]
      exact fun h ↦ hi_ne (hchild_inj l i (node l ω i) h)
    have hsep : (b (l + 1))⁻¹ ≤ dist (node (l + 1) ω' i) (node (l + 1) ω i) :=
      hP_sep (l + 1) i (hnode_mem (l + 1) ω' i) (hnode_mem (l + 1) ω i) hchild_ne
    have hd1 : dist (φ ω' i) (node (l + 1) ω' i) < (1 / 6) * (b (l + 1))⁻¹ :=
      (hφ_dist ω' (l + 1) i).trans_lt (by linarith [hsep_rad (l + 1) i])
    have hd2 : dist (φ ω i) (node (l + 1) ω i) < (1 / 6) * (b (l + 1))⁻¹ :=
      (hφ_dist ω (l + 1) i).trans_lt (by linarith [hsep_rad (l + 1) i])
    have htri1 := dist_triangle (node (l + 1) ω' i) (φ ω' i) (node (l + 1) ω i)
    have htri2 := dist_triangle (φ ω' i) (φ ω i) (node (l + 1) ω i)
    rw [dist_comm (node (l + 1) ω' i) (φ ω' i)] at htri1
    have hbm_le : (b m)⁻¹ ≤ (b (l + 1))⁻¹ :=
      inv_anti₀ (zero_lt_one.trans (hb_one (l + 1))) (hb_mono (Nat.succ_le_of_lt hl_lt))
    have hbm_pos : 0 < (b m)⁻¹ := inv_pos.mpr (zero_lt_one.trans (hb_one m))
    linarith [dist_le_pi_dist (φ ω') (φ ω) i]

/-- Uniform infinite product probability measure on `∀ k : ℕ, ∀ i : ι, Fin (M k i)` with exact
formulas for prefix cylinders and single-step restricted cylinders. -/
private lemma exists_uniform_infinitePi {ι : Type*} [Fintype ι]
    {M : ℕ → ι → ℕ} (hM_pos : ∀ k i, 1 ≤ M k i) :
    ∃ ν_sym : Measure (∀ k : ℕ, ∀ i : ι, Fin (M k i)),
      IsProbabilityMeasure ν_sym ∧
      (∀ (ω : ∀ k, ∀ i, Fin (M k i)) (m : ℕ),
        ν_sym {ω' | ∀ l < m, ω' l = ω l} =
          ENNReal.ofReal (∏ l ∈ Finset.range m, (∏ i, (M l i : ℝ))⁻¹)) ∧
      (∀ (ω : ∀ k, ∀ i, Fin (M k i)) (m : ℕ) (S : ∀ i, Finset (Fin (M m i))),
        ν_sym {ω' | (∀ l < m, ω' l = ω l) ∧ ∀ i, ω' m i ∈ S i} =
          ENNReal.ofReal
            ((∏ l ∈ Finset.range (m + 1), (∏ i, (M l i : ℝ))⁻¹) * ∏ i, ((S i).card : ℝ))) := by
  classical
  let X : ℕ → Type _ := fun k ↦ ∀ i : ι, Fin (M k i)
  have hcard_eq : ∀ k, Fintype.card (X k) = ∏ i, M k i := fun k ↦ by
    simp [X, Fintype.card_pi, Fintype.card_fin]
  have hcard_pos : ∀ k, 0 < Fintype.card (X k) := fun k ↦ by
    rw [hcard_eq k]
    exact Finset.prod_pos fun i _ ↦ Nat.lt_of_lt_of_le Nat.zero_lt_one (hM_pos k i)
  let μ_step : ∀ k, Measure (X k) := fun k ↦
    (Fintype.card (X k) : ℝ≥0∞)⁻¹ • Measure.count
  have hprob : ∀ k, IsProbabilityMeasure (μ_step k) := fun k ↦ ⟨by
    simp only [μ_step, smul_apply, smul_eq_mul]
    rw [← Finset.coe_univ, Measure.count_apply_finset, Finset.card_univ]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (hcard_pos k).ne')
      (ENNReal.natCast_ne_top _)⟩
  let ν_sym : Measure (∀ k, X k) := Measure.infinitePi μ_step
  have hμ_sing : ∀ k (a : X k), μ_step k {a} = ENNReal.ofReal ((∏ i, (M k i : ℝ))⁻¹) := fun k a ↦ by
    simp only [μ_step, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one, hcard_eq k,
      Nat.cast_prod]
    have hprod_pos : 0 < ∏ i : ι, (M k i : ℝ) :=
      Finset.prod_pos fun i _ ↦ by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (hM_pos k i)
    rw [ENNReal.ofReal_inv_of_pos hprod_pos,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Nat.cast_nonneg _)]
    simp only [ENNReal.ofReal_natCast]
  have hμ_pi : ∀ (m : ℕ) (S : ∀ i, Finset (Fin (M m i))),
      μ_step m (Fintype.piFinset S : Set (X m)) =
        ENNReal.ofReal ((∏ i, (M m i : ℝ))⁻¹ * ∏ i, ((S i).card : ℝ)) := fun m S ↦ by
    simp only [μ_step, smul_apply, smul_eq_mul, Measure.count_apply_finset, hcard_eq m,
      Nat.cast_prod]
    rw [Fintype.card_piFinset, Nat.cast_prod]
    have hprod_pos : 0 < ∏ i : ι, (M m i : ℝ) :=
      Finset.prod_pos fun i _ ↦ by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (hM_pos m i)
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hprod_pos.le), ENNReal.ofReal_inv_of_pos hprod_pos,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Nat.cast_nonneg _),
      ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Nat.cast_nonneg _)]
    simp only [ENNReal.ofReal_natCast]
  refine ⟨ν_sym, inferInstance, fun ω m ↦ ?_, fun ω m S ↦ ?_⟩
  · have hset : {ω' : ∀ k, X k | ∀ l < m, ω' l = ω l} =
        Set.pi (Finset.range m : Set ℕ) (fun l ↦ {ω l}) := by
      ext ω'; simp
    rw [hset, Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete)]
    simp_rw [hμ_sing]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun l _ ↦
      inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _))]
  · let A : ∀ l : ℕ, Set (X l) := fun l ↦
      if h : l = m then h ▸ (Fintype.piFinset S : Set (X m)) else {ω l}
    have hset : {ω' : ∀ k, X k | (∀ l < m, ω' l = ω l) ∧ ∀ i, ω' m i ∈ S i} =
        Set.pi (Finset.range (m + 1) : Set ℕ) A := by
      ext ω'
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
      constructor
      · rintro ⟨hlt, hm⟩ l hl
        by_cases hlm : l = m
        · subst hlm; simp only [A, ↓reduceDIte, Finset.mem_coe]; exact Fintype.mem_piFinset.mpr hm
        · simp only [A, hlm, ↓reduceDIte, Set.mem_singleton_iff]; exact hlt l (by omega)
      · intro h
        refine ⟨fun l hl ↦ ?_, fun i ↦ ?_⟩
        · have hne : l ≠ m := by omega
          simpa only [A, hne, ↓reduceDIte, Set.mem_singleton_iff] using h l (by omega)
        · have h1 := h m (Nat.lt_succ_self m)
          simp only [A, ↓reduceDIte, Finset.mem_coe] at h1
          exact Fintype.mem_piFinset.mp h1 i
    rw [hset, Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete), Finset.prod_range_succ]
    have hpre : ∏ l ∈ Finset.range m, μ_step l (A l) =
        ∏ l ∈ Finset.range m, ENNReal.ofReal ((∏ i, (M l i : ℝ))⁻¹) :=
      Finset.prod_congr rfl fun l hl ↦ by
        simp only [A, (Finset.mem_range.mp hl).ne, ↓reduceDIte]; exact hμ_sing l (ω l)
    have hlast : μ_step m (A m) =
        ENNReal.ofReal ((∏ i, (M m i : ℝ))⁻¹ * ∏ i, ((S i).card : ℝ)) := by
      simp only [A, ↓reduceDIte]; exact hμ_pi m S
    rw [hpre, hlast, ← ENNReal.ofReal_prod_of_nonneg (fun l _ ↦
      inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)),
      ← ENNReal.ofReal_mul (Finset.prod_nonneg fun l _ ↦
        inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)),
      Finset.prod_range_succ, mul_assoc]

/-- Telescoped upper bound on the inverse branching-factor product along `Finset.range k`. -/
private lemma cylMass_le_telescope {ι : Type*} [Fintype ι]
    {b : ℕ → ℝ} {C δ τ : ι → ℝ} {κ : ℝ} {M : ℕ → ι → ℕ}
    (hC_pos : ∀ i, 0 < C i) (hκ : 0 < κ) (hb_one : ∀ k, 1 < b k)
    (hM_ge : ∀ l i,
      (1 / 2) * ((C i) ^ 2)⁻¹ * (8 * κ) ^ (-δ i) * (b (l + 1) * (b l) ^ (-τ i)) ^ (δ i) ≤
        (M l i : ℝ))
    (k : ℕ) :
    ∏ l ∈ Finset.range k, (∏ i, (M l i : ℝ))⁻¹ ≤
      (b 0) ^ (∑ i, δ i) * (max 1 (∏ i, 2 * (C i) ^ 2 * (8 * κ) ^ (δ i))) ^ k *
        (b k) ^ (-(∑ i, δ i)) * ∏ l ∈ Finset.range k, (b l) ^ (∑ i, (τ i - 1) * δ i) := by
  have hb_pos : ∀ l, 0 < b l := fun l ↦ zero_lt_one.trans (hb_one l)
  set K_low : ℝ := ∏ i, 2 * (C i) ^ 2 * (8 * κ) ^ (δ i)
  set K_low' : ℝ := max 1 K_low
  have hstep : ∀ l, (∏ i, (M l i : ℝ))⁻¹ ≤
      K_low' * ((b (l + 1)) ^ (-(∑ i, δ i)) * (b l) ^ (∑ i, τ i * δ i)) := fun l ↦ by
    have hcoord : ∀ i, (M l i : ℝ)⁻¹ ≤
        (2 * (C i) ^ 2 * (8 * κ) ^ (δ i)) * ((b (l + 1)) ^ (-δ i) * (b l) ^ (τ i * δ i)) :=
      fun i ↦ by
        have hr_pos : 0 < b (l + 1) * (b l) ^ (-τ i) :=
          mul_pos (hb_pos (l + 1)) (Real.rpow_pos_of_pos (hb_pos l) (-τ i))
        have hL_pos : 0 < (1 / 2) * ((C i) ^ 2)⁻¹ * (8 * κ) ^ (-δ i) *
            (b (l + 1) * (b l) ^ (-τ i)) ^ (δ i) :=
          mul_pos (mul_pos (mul_pos (by norm_num) (inv_pos.mpr (pow_pos (hC_pos i) 2)))
            (Real.rpow_pos_of_pos (by positivity) (-δ i)))
            (Real.rpow_pos_of_pos hr_pos (δ i))
        refine (inv_anti₀ hL_pos (hM_ge l i)).trans_eq ?_
        rw [Real.mul_rpow (hb_pos (l + 1)).le (Real.rpow_nonneg (hb_pos l).le _),
          ← Real.rpow_mul (hb_pos l).le, neg_mul,
          mul_inv, mul_inv, mul_inv, inv_inv, mul_inv,
          ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 8 * κ), neg_neg,
          ← Real.rpow_neg (hb_pos (l + 1)).le, ← Real.rpow_neg (hb_pos l).le, neg_neg]
        norm_num
    have hprod_le : (∏ i, (M l i : ℝ))⁻¹ ≤
        K_low * ((b (l + 1)) ^ (-(∑ i, δ i)) * (b l) ^ (∑ i, τ i * δ i)) := by
      rw [← Finset.prod_inv_distrib]
      calc ∏ i, (M l i : ℝ)⁻¹
          ≤ ∏ i, (2 * (C i) ^ 2 * (8 * κ) ^ (δ i)) *
              ((b (l + 1)) ^ (-δ i) * (b l) ^ (τ i * δ i)) :=
            Finset.prod_le_prod₀ (fun i _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) fun i _ ↦ hcoord i
        _ = K_low * ((∏ i, (b (l + 1)) ^ (-δ i)) * ∏ i, (b l) ^ (τ i * δ i)) := by
            rw [Finset.prod_mul_distrib,
              Finset.prod_mul_distrib (f := fun i ↦ (b (l + 1)) ^ (-δ i))]
        _ = K_low * ((b (l + 1)) ^ (-(∑ i, δ i)) * (b l) ^ (∑ i, τ i * δ i)) := by
            rw [← Real.rpow_sum_of_pos (hb_pos (l + 1)), ← Real.rpow_sum_of_pos (hb_pos l),
              Finset.sum_neg_distrib]
    exact hprod_le.trans (mul_le_mul_of_nonneg_right (le_max_right 1 K_low)
      (mul_nonneg (Real.rpow_nonneg (hb_pos (l + 1)).le _) (Real.rpow_nonneg (hb_pos l).le _)))
  have hprod : ∏ l ∈ Finset.range k, (∏ i, (M l i : ℝ))⁻¹ ≤
      K_low' ^ k *
        ∏ l ∈ Finset.range k, (b (l + 1)) ^ (-(∑ i, δ i)) * (b l) ^ (∑ i, τ i * δ i) := by
    refine (Finset.prod_le_prod₀
      (fun l _ ↦ inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _))
      fun l _ ↦ hstep l).trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  refine hprod.trans_eq ?_
  have hinv : (b 0) ^ (∑ i, δ i) * (b 0) ^ (-(∑ i, δ i)) = 1 := by
    rw [← Real.rpow_add (hb_pos 0), add_neg_cancel, Real.rpow_zero]
  have htel := prod_range_rpow_telescope_inv (b := b) (δ := δ) (τ := τ) hb_pos k
  have hre : K_low' ^ k *
      (∏ l ∈ Finset.range k, (b (l + 1)) ^ (-(∑ i, δ i)) * (b l) ^ (∑ i, τ i * δ i)) =
      K_low' ^ k * ((b 0) ^ (∑ i, δ i) * ((b 0) ^ (-(∑ i, δ i)) *
        ∏ l ∈ Finset.range k, (b (l + 1)) ^ (-(∑ i, δ i)) * (b l) ^ (∑ i, τ i * δ i))) := by
    rw [← mul_assoc ((b 0) ^ (∑ i, δ i)), hinv, one_mul]
  rw [hre, htel]; ring

/-- Coordinate-wise upper bound on the number of level-`(m + 1)` child indices landing inside
`Metric.ball (x i) (5 * r)` in Subcase 2 (`r < (b m) ^ (-τ_min)`). -/
private lemma subcase2_coord_card_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {δ C r₀ b₁ b₂ τ_i τ_min r : ℝ}
    {P₂ : Set X} {M : ℕ} {child : Fin M → X} {p x : X}
    (hreg : IsOpenBallAhlforsRegularWith μ δ C r₀)
    (hb₁ : 1 < b₁) (hb₂ : 1 < b₂) (hr_pos : 0 < r)
    (hτ_min : τ_min ≤ τ_i) (hr_low : (1 / 4) * b₂⁻¹ < r) (hr_lt : r < b₁ ^ (-τ_min))
    (hP_sep : Metric.IsSeparatedBy b₂⁻¹ P₂)
    (hcov_rad : b₂⁻¹ ≤ (1 / 2) * b₁ ^ (-τ_i)) (hhor : 8 * b₁ ^ (-τ_min) < r₀)
    (hchild_inj : Function.Injective child)
    (hchild_mem : ∀ a, child a ∈ P₂)
    (hM_le : M ≤ (P₂ ∩ Metric.ball p ((1 / 2) * b₁ ^ (-τ_i))).ncard)
    (S : Finset (Fin M)) (hS_sub : ∀ a ∈ S, child a ∈ Metric.ball x (5 * r)) :
    (S.card : ℝ) ≤
      (C ^ 2 * (15 : ℝ) ^ δ) * b₂ ^ δ * b₁ ^ (-(max (-Real.log r / Real.log b₁) τ_i * δ)) := by
  classical
  have hb₁_pos : 0 < b₁ := zero_lt_one.trans hb₁
  have hb₂_pos : 0 < b₂ := zero_lt_one.trans hb₂
  set t : ℝ := -Real.log r / Real.log b₁
  have hr_eq : b₁ ^ (-t) = r := by
    rw [Real.rpow_def_of_pos hb₁_pos]
    have hexp : Real.log b₁ * (-t) = Real.log r := by
      simp only [t]; field_simp [(Real.log_pos hb₁).ne']
    rw [hexp, Real.exp_log hr_pos]
  by_cases hti : t ≤ τ_i
  · rw [max_eq_right hti]
    have hrad_le : b₁ ^ (-τ_i) ≤ b₁ ^ (-τ_min) :=
      Real.rpow_le_rpow_of_exponent_le hb₁.le (neg_le_neg hτ_min)
    have hhor' : 3 / 2 * ((1 / 2) * b₁ ^ (-τ_i)) < r₀ := by
      have : 0 < b₁ ^ (-τ_min) := Real.rpow_pos_of_pos hb₁_pos _
      linarith
    have hcard_le : S.card ≤ (P₂ ∩ Metric.ball p ((1 / 2) * b₁ ^ (-τ_i))).ncard :=
      (show S.card ≤ M by simpa only [Fintype.card_fin] using Finset.card_le_univ S).trans hM_le
    have hncard := openBallAhlfors_ncard_inter_ball_le hreg hP_sep p
      (inv_pos.mpr hb₂_pos) hcov_rad hhor'
    have h3_le : (3 : ℝ) ^ δ * (1 / 2 : ℝ) ^ δ ≤ (15 : ℝ) ^ δ := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]
      exact Real.rpow_le_rpow (by norm_num) (by norm_num) hreg.nonneg_dim
    have hstep_eq : C ^ 2 * (3 : ℝ) ^ δ * (((1 / 2) * b₁ ^ (-τ_i)) / b₂⁻¹) ^ δ =
        (C ^ 2 * ((3 : ℝ) ^ δ * (1 / 2 : ℝ) ^ δ)) * b₂ ^ δ * b₁ ^ (-(τ_i * δ)) := by
      have hrp : 0 < b₁ ^ (-τ_i) := Real.rpow_pos_of_pos hb₁_pos _
      rw [div_inv_eq_mul, mul_assoc (1 / 2 : ℝ),
        Real.mul_rpow (by norm_num) (mul_pos hrp hb₂_pos).le,
        Real.mul_rpow hrp.le hb₂_pos.le, ← Real.rpow_mul hb₁_pos.le, neg_mul]
      ring
    have hfac : 0 ≤ b₂ ^ δ * b₁ ^ (-(τ_i * δ)) :=
      mul_nonneg (Real.rpow_nonneg hb₂_pos.le _) (Real.rpow_nonneg hb₁_pos.le _)
    refine (Nat.cast_le.mpr hcard_le).trans ((hncard.trans_eq hstep_eq).trans ?_)
    rw [mul_assoc _ (b₂ ^ δ), mul_assoc _ (b₂ ^ δ)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3_le (sq_nonneg C)) hfac
  · rw [max_eq_left (le_of_not_ge hti)]
    have h1 : b₂⁻¹ ≤ 5 * r := by linarith
    have hhor' : 3 / 2 * (5 * r) < r₀ := by linarith
    have hfin_ball := openBallAhlfors_finite_inter_ball_of_isSeparatedBy hreg hP_sep x
      (inv_pos.mpr hb₂_pos) h1 hhor'
    have hcard_le : S.card ≤ (P₂ ∩ Metric.ball x (5 * r)).ncard := by
      rw [Set.ncard_eq_toFinset_card _ hfin_ball, ← Finset.card_image_of_injective S hchild_inj]
      refine Finset.card_le_card fun y hy ↦ ?_
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
      exact (Set.Finite.mem_toFinset hfin_ball).mpr ⟨hchild_mem a, hS_sub a ha⟩
    have hncard := openBallAhlfors_ncard_inter_ball_le hreg hP_sep x
      (inv_pos.mpr hb₂_pos) h1 hhor'
    have hstep_eq : C ^ 2 * (3 : ℝ) ^ δ * (5 * r / b₂⁻¹) ^ δ =
        (C ^ 2 * (15 : ℝ) ^ δ) * b₂ ^ δ * b₁ ^ (-(t * δ)) := by
      rw [div_inv_eq_mul, mul_assoc (5 : ℝ),
        Real.mul_rpow (by norm_num) (mul_pos hr_pos hb₂_pos).le,
        Real.mul_rpow hr_pos.le hb₂_pos.le, ← hr_eq, ← Real.rpow_mul hb₁_pos.le, neg_mul]
      have h35 : (3 : ℝ) ^ δ * (5 : ℝ) ^ δ = (15 : ℝ) ^ δ := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
      have hre : C ^ 2 * (3 : ℝ) ^ δ * ((5 : ℝ) ^ δ * (b₁ ^ (-(t * δ)) * b₂ ^ δ)) =
          C ^ 2 * ((3 : ℝ) ^ δ * (5 : ℝ) ^ δ) * b₂ ^ δ * b₁ ^ (-(t * δ)) := by ring
      rw [hre, h35]
    exact (Nat.cast_le.mpr hcard_le).trans (hncard.trans_eq hstep_eq)

/-- Constructs uniform branching factors `M k i ≥ 1` and injective child maps
`childCoord k i p : Fin (M k i) → F i` into `P' i (k + 1) ∩ B(p, (1 / 2) * (b k) ^ (-τ i))`. -/
private lemma exists_childCoord_of_tail {ι : Type*} [Fintype ι] [Nonempty ι]
    {F : ι → Type*} [∀ i, MetricSpace (F i)] [∀ i, MeasurableSpace (F i)]
    [∀ i, OpensMeasurableSpace (F i)] {μ : ∀ i, Measure (F i)} {δ C r₀ : ι → ℝ}
    (hreg : ∀ i, IsOpenBallAhlforsRegularWith (μ i) (δ i) (C i) (r₀ i))
    {b : ℕ → ℝ} {P' : ∀ i, ℕ → Set (F i)} {τ : ι → ℝ} {κ : ℝ}
    (hκ : 0 < κ) (hb_one : ∀ k, 1 < b k)
    (hP_cov : ∀ k i, Metric.IsSeparatedBy (b k)⁻¹ (P' i k) ∧
      ∀ x : F i, ∃ p ∈ P' i k, dist p x ≤ κ * (b k)⁻¹)
    (hcov_rad : ∀ k i, max 1 (4 * κ) * (b (k + 1))⁻¹ < (1 / 2) * (b k) ^ (-τ i))
    (hhor1 : ∀ k i, 8 * (b k) ^ (-Finset.univ.inf' Finset.univ_nonempty τ) < r₀ i)
    (hhor2 : ∀ k i, 2 * κ * (b (k + 1))⁻¹ < r₀ i) :
    ∃ (M : ℕ → ι → ℕ) (childCoord : ∀ k i, F i → Fin (M k i) → F i),
      (∀ k i, 1 ≤ M k i) ∧
      (∀ k i, (1 / 2) * ((C i) ^ 2)⁻¹ * (8 * κ) ^ (-δ i) *
          (b (k + 1) * (b k) ^ (-τ i)) ^ (δ i) ≤ (M k i : ℝ)) ∧
      (∀ k i p, M k i ≤ (P' i (k + 1) ∩ Metric.ball p ((1 / 2) * (b k) ^ (-τ i))).ncard) ∧
      (∀ k i p, Function.Injective (childCoord k i p)) ∧
      (∀ k i p a, childCoord k i p a ∈ P' i (k + 1) ∧
        dist (childCoord k i p a) p < (1 / 2) * (b k) ^ (-τ i)) := by
  classical
  have hb_pos : ∀ k, 0 < b k := fun k ↦ zero_lt_one.trans (hb_one k)
  set τ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty τ
  have hrad_le_min : ∀ k i, (b k) ^ (-τ i) ≤ (b k) ^ (-τ_min) := fun k i ↦
    Real.rpow_le_rpow_of_exponent_le (hb_one k).le
      (neg_le_neg (Finset.inf'_le τ (Finset.mem_univ i)))
  let L : ℕ → ι → ℝ := fun k i ↦
    ((C i) ^ 2)⁻¹ * (8 * κ) ^ (-δ i) * (b (k + 1) * (b k) ^ (-τ i)) ^ (δ i)
  let M : ℕ → ι → ℕ := fun k i ↦ max 1 ⌊L k i⌋₊
  have hchild_fin : ∀ k i (p : F i),
      (P' i (k + 1) ∩ Metric.ball p ((1 / 2) * (b k) ^ (-τ i))).Finite := fun k i p ↦ by
    have h1 : (b (k + 1))⁻¹ ≤ (1 / 2) * (b k) ^ (-τ i) := by
      have : (1 : ℝ) ≤ max 1 (4 * κ) := le_max_left _ _
      have : 0 < (b (k + 1))⁻¹ := inv_pos.mpr (hb_pos (k + 1))
      nlinarith [hcov_rad k i]
    have hhor : 3 / 2 * ((1 / 2) * (b k) ^ (-τ i)) < r₀ i := by
      have : 0 < (b k) ^ (-τ_min) := Real.rpow_pos_of_pos (hb_pos k) _
      linarith [hrad_le_min k i, hhor1 k i]
    exact openBallAhlfors_finite_inter_ball_of_isSeparatedBy (hreg i) (hP_cov (k + 1) i).1 p
      (inv_pos.mpr (hb_pos (k + 1))) h1 hhor
  have hM_le_ncard : ∀ k i (p : F i),
      M k i ≤ (P' i (k + 1) ∩ Metric.ball p ((1 / 2) * (b k) ^ (-τ i))).ncard := fun k i p ↦ by
    have hlarge : 4 * κ * (b (k + 1))⁻¹ < (1 / 2) * (b k) ^ (-τ i) := by
      have : 4 * κ ≤ max 1 (4 * κ) := le_max_right _ _
      have : 0 < (b (k + 1))⁻¹ := inv_pos.mpr (hb_pos (k + 1))
      nlinarith [hcov_rad k i]
    have hr₀' : ((1 / 2) * (b k) ^ (-τ i)) / 2 < r₀ i := by
      have : 0 < (b k) ^ (-τ_min) := Real.rpow_pos_of_pos (hb_pos k) _
      linarith [hrad_le_min k i, hhor1 k i]
    obtain ⟨hne1, hlow⟩ := le_ncard_inter_ball_of_cover_openBallAhlfors (hreg i) p hκ
      (inv_pos.mpr (hb_pos (k + 1))) (hP_cov (k + 1) i).2 hlarge hr₀' (hhor2 k i)
      (hchild_fin k i p)
    have hL_le : L k i ≤
        ((P' i (k + 1) ∩ Metric.ball p ((1 / 2) * (b k) ^ (-τ i))).ncard : ℝ) := by
      refine le_trans (le_of_eq ?_) hlow
      simp only [L]
      have hr_pos : 0 < (b k) ^ (-τ i) := Real.rpow_pos_of_pos (hb_pos k) _
      have hmul : ((1 / 2) * (b k) ^ (-τ i)) / (b (k + 1))⁻¹ =
          (1 / 2) * (b (k + 1) * (b k) ^ (-τ i)) := by rw [div_inv_eq_mul]; ring
      have h8κ : (4 * κ) ^ (-δ i) * (1 / 2 : ℝ) ^ (δ i) = (8 * κ) ^ (-δ i) := by
        rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
          ← Real.mul_rpow (by positivity) zero_le_two]; congr 1; ring
      rw [hmul, Real.mul_rpow (by norm_num) (mul_pos (hb_pos (k + 1)) hr_pos).le, ← h8κ]; ring
    exact max_le hne1 (Nat.floor_le_of_le hL_le)
  have hM_le_card : ∀ k i (p : F i), M k i ≤ (hchild_fin k i p).toFinset.card := fun k i p ↦ by
    rw [← Set.ncard_eq_toFinset_card _ (hchild_fin k i p)]; exact hM_le_ncard k i p
  let childCoord : ∀ k i, F i → Fin (M k i) → F i := fun k i p a ↦
    (((hchild_fin k i p).toFinset.equivFin).symm
      ⟨a.1, Nat.lt_of_lt_of_le a.2 (hM_le_card k i p)⟩).1
  refine ⟨M, childCoord, fun k i ↦ le_max_left 1 _, fun k i ↦ ?_, hM_le_ncard, ?_, ?_⟩
  · refine le_trans (le_of_eq (by dsimp only [L]; ring)) (half_le_max_one_floor (L k i))
  · intro k i p a₁ a₂ heq
    have hfin := ((hchild_fin k i p).toFinset.equivFin).symm.injective (Subtype.ext heq)
    exact Fin.ext (by simpa using congrArg Fin.val hfin)
  · intro k i p a
    have hmem := (Set.Finite.mem_toFinset (hchild_fin k i p)).mp
      (((hchild_fin k i p).toFinset.equivFin).symm
        ⟨a.1, Nat.lt_of_lt_of_le a.2 (hM_le_card k i p)⟩).2
    exact ⟨hmem.1, Metric.mem_ball.mp hmem.2⟩

/-- Core fixed-level Frostman lower bound from clean tail data `(b, P')`. -/
theorem dimH_rect_inter_liminfApproxSet_ge_of_tail {ι : Type*} [Fintype ι] [Nonempty ι]
    {F : ι → Type*} [∀ i, MetricSpace (F i)] [∀ i, CompleteSpace (F i)]
    [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)]
    (hTB : ∀ i, TotallyBounded (Set.univ : Set (F i)))
    {μ : ∀ i, Measure (F i)} {δ C r₀ : ι → ℝ}
    (hreg : ∀ i, IsOpenBallAhlforsRegularWith (μ i) (δ i) (C i) (r₀ i))
    {b : ℕ → ℝ} {P' : ∀ i, ℕ → Set (F i)} {τ : ι → ℝ} {h' κ : ℝ}
    (hκ : 0 < κ) (hh'_one : 1 < h') (hτ_gt : ∀ i, 1 < τ i)
    (hα_nn : 0 ≤ Filter.limsup (cumLogRatio b) atTop)
    (hb_one : ∀ k, 1 < b k) (hgrow : ∀ k, h' ≤ growthRatio b k)
    (hP_cov : ∀ k i, Metric.IsSeparatedBy (b k)⁻¹ (P' i k) ∧
      ∀ x : F i, ∃ p ∈ P' i k, dist p x ≤ κ * (b k)⁻¹)
    (hshrink : ∀ k i, (b (k + 1)) ^ (-τ i) < (1 / 4) * (b k) ^ (-τ i))
    (hsep_rad : ∀ k i, (b k) ^ (-τ i) < (1 / 4) * (b k)⁻¹)
    (hcov_rad : ∀ k i, max 1 (4 * κ) * (b (k + 1))⁻¹ < (1 / 2) * (b k) ^ (-τ i))
    (hhor1 : ∀ k i, 8 * (b k) ^ (-Finset.univ.inf' Finset.univ_nonempty τ) < r₀ i)
    (hhor2 : ∀ k i, 2 * κ * (b (k + 1))⁻¹ < r₀ i)
    (p₀ : ∀ i, F i) (hp₀ : ∀ i, p₀ i ∈ P' i 0) :
    ENNReal.ofReal (liminfDimFormula δ τ (Filter.limsup (cumLogRatio b) atTop)) ≤
      dimH ((Set.univ.pi fun i ↦ Metric.ball (p₀ i) ((b 0) ^ (-τ i))) ∩
        ⋂ k : ℕ, Set.univ.pi fun i ↦ ⋃ p ∈ P' i k, Metric.ball p ((b k) ^ (-τ i))) := by
  classical
  have _ : ∀ i, SecondCountableTopology (F i) := fun i ↦
    secondCountableTopology_of_totallyBounded_univ (hTB i)
  have _ : BorelSpace (∀ i, F i) := Pi.borelSpace
  have hb_pos : ∀ k, 0 < b k := fun k ↦ zero_lt_one.trans (hb_one k)
  have hb_strictMono : StrictMono b := strictMono_nat_of_lt_succ fun k ↦ by
    have hmul : h' * Real.log (b k) ≤ Real.log (b (k + 1)) :=
      (le_div_iff₀ (Real.log_pos (hb_one k))).mp (hgrow k)
    rw [← Real.exp_log (hb_pos k), ← Real.exp_log (hb_pos (k + 1))]
    exact Real.exp_lt_exp.mpr (by nlinarith [Real.log_pos (hb_one k)])
  set τ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty τ
  have hτ_min_le : ∀ i, τ_min ≤ τ i := fun i ↦ Finset.inf'_le τ (Finset.mem_univ i)
  have hτ_min_pos : 0 < τ_min := by
    obtain ⟨i_min, _, hi_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty τ
    rw [show τ_min = τ i_min from hi_min]; exact zero_lt_one.trans (hτ_gt i_min)
  have hcov_rad1 : ∀ k i, (b (k + 1))⁻¹ ≤ (1 / 2) * (b k) ^ (-τ i) := fun k i ↦ by
    have : (1 : ℝ) ≤ max 1 (4 * κ) := le_max_left _ _
    have : 0 < (b (k + 1))⁻¹ := inv_pos.mpr (hb_pos (k + 1))
    nlinarith [hcov_rad k i]
  obtain ⟨M, childCoord, hM_one, hM_half, hM_le_ncard, hchild_inj, hchild_mem⟩ :=
    exists_childCoord_of_tail hreg hκ hb_one hP_cov hcov_rad hhor1 hhor2
  obtain ⟨node, φ, hnode_succ, hnode_eq_of_lt, hφ_dist, hφ_meas, hrange_sub, hsep_coding⟩ :=
    exists_cantor_coding childCoord p₀ hp₀ hb_one hb_strictMono.monotone
      (fun k i ↦ (hP_cov k i).1) hchild_inj hchild_mem hshrink hsep_rad
  obtain ⟨ν_sym, _, hν_pref, hν_step⟩ := exists_uniform_infinitePi hM_one
  let ν : Measure (∀ i, F i) := ν_sym.map φ
  have hν_range_ne : ν (Set.range φ) ≠ 0 := by
    have h1 : (1 : ℝ≥0∞) ≤ ν (Set.range φ) := by
      calc (1 : ℝ≥0∞) = ν_sym Set.univ := measure_univ.symm
        _ = ν_sym (φ ⁻¹' Set.range φ) := by simp
        _ ≤ ν (Set.range φ) := Measure.le_map_apply hφ_meas.aemeasurable (Set.range φ)
    exact (zero_lt_one.trans_le h1).ne'
  set α : ℝ := Filter.limsup (cumLogRatio b) atTop
  set d : ℝ := liminfDimFormula δ τ α
  refine (ofReal_le_dimH_of_le_lowerLocalDim hν_range_ne ?_).trans (dimH_mono hrange_sub)
  rintro _ ⟨ω, rfl⟩
  rw [le_lowerLocalDim_iff]
  intro s hs_lt
  by_cases hs_pos : 0 < s
  · have hevt_grow : ∀ᶠ k in atTop, 1 < b k ∧ h' ≤ growthRatio b k :=
      Filter.Eventually.of_forall fun k ↦ ⟨hb_one k, hgrow k⟩
    have hb_atTop := tendsto_atTop_of_eventually_growthRatio_ge hh'_one hevt_grow
    have hlog_atTop := tendsto_log_atTop_of_eventually_growthRatio_ge hh'_one hevt_grow
    have hnat_div := tendsto_nat_div_log_zero_of_eventually_growthRatio_ge hh'_one hevt_grow
    set δ_sum : ℝ := ∑ i, δ i
    set B_sum : ℝ := ∑ i, (τ i - 1) * δ i
    set C_root : ℝ := (b 0) ^ δ_sum
    set K_low' : ℝ := max 1 (∏ i, 2 * (C i) ^ 2 * (8 * κ) ^ (δ i))
    set K_up : ℝ := ∏ i, (C i) ^ 2 * (15 : ℝ) ^ (δ i)
    have hB_nn : 0 ≤ B_sum :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hτ_gt i).le) (hreg i).nonneg_dim
    have hC_root_pos : 0 < C_root := Real.rpow_pos_of_pos (hb_pos 0) _
    have hKup_ge_one : 1 ≤ K_up := Finset.one_le_prod₀ fun i _ ↦
      one_le_mul_of_one_le_of_one_le (by nlinarith [(hreg i).one_le_C])
        (Real.one_le_rpow (by norm_num) (hreg i).nonneg_dim)
    have hKup_pos : 0 < K_up := zero_lt_one.trans_le hKup_ge_one
    have hKlow_ge_one : 1 ≤ K_low' := le_max_left _ _
    set ε : ℝ := τ_min * (d - s) / 4
    have hε_pos : 0 < ε := by positivity
    have hevt_α : ∀ᶠ m in atTop, cumLogRatio b m < α + ε / (B_sum + 1) :=
      Filter.eventually_lt_of_limsup_lt
        (by have : 0 < ε / (B_sum + 1) := div_pos hε_pos (by linarith); linarith)
        (isBoundedUnder_cumLogRatio hh'_one hevt_grow)
    have hevt_log : ∀ᶠ m in atTop, Real.log (C_root * K_up) / Real.log (b m) < ε :=
      (tendsto_order.mp (tendsto_const_nhds.div_atTop hlog_atTop)).2 ε hε_pos
    have hevt_K : ∀ᶠ m : ℕ in atTop,
        (((m + 1 : ℕ) : ℝ) / Real.log (b m)) * Real.log K_low' < ε := by
      have hsum : Tendsto (fun m : ℕ ↦ (m : ℝ) / Real.log (b m) + 1 / Real.log (b m))
          atTop (𝓝 0) := by
        simpa only [add_zero] using hnat_div.add (tendsto_const_nhds.div_atTop hlog_atTop)
      have hmul0 : Tendsto (fun m : ℕ ↦ ((m : ℝ) / Real.log (b m) + 1 / Real.log (b m)) *
          Real.log K_low') atTop (𝓝 0) := by
        simpa only [zero_mul] using hsum.mul_const (Real.log K_low')
      exact (tendsto_order.mp (hmul0.congr fun m ↦ by push_cast; rw [add_div])).2 ε hε_pos
    obtain ⟨k_ε, hk_ε⟩ := Filter.eventually_atTop.mp (hevt_α.and (hevt_log.and hevt_K))
    filter_upwards [Ioo_mem_nhdsGT (mul_pos (by norm_num : (0 : ℝ) < 1 / 4)
      (inv_pos.mpr (hb_pos k_ε)))] with r ⟨hr_pos, hr_lt⟩
    have hex_n : ∃ n : ℕ, (1 / 4) * (b (n + 1))⁻¹ < r := by
      have htend : Tendsto (fun n ↦ (1 / 4) * (b (n + 1))⁻¹) atTop (𝓝 0) := by
        simpa only [mul_zero, Function.comp_apply] using
          (tendsto_inv_atTop_zero.comp (hb_atTop.comp (tendsto_add_atTop_nat 1))).const_mul (1 / 4)
      exact ((tendsto_order.mp htend).2 r hr_pos).exists
    set m : ℕ := Nat.find hex_n
    have hm_low : (1 / 4) * (b (m + 1))⁻¹ < r := Nat.find_spec hex_n
    have hm_ge : k_ε ≤ m := by
      by_contra hlt
      have hinv : (b k_ε)⁻¹ ≤ (b (m + 1))⁻¹ :=
        inv_anti₀ (hb_pos (m + 1)) (hb_strictMono.monotone (Nat.succ_le_of_lt (not_le.mp hlt)))
      linarith
    have hm_high : r ≤ (1 / 4) * (b m)⁻¹ := by
      cases hm_eq : m with
      | zero => rw [← Nat.eq_zero_of_le_zero (hm_eq ▸ hm_ge)]; exact hr_lt.le
      | succ m' => exact le_of_not_gt (Nat.find_min hex_n (show m' < m by omega))
    obtain ⟨hα_m, hlogC_m, hK_m⟩ := hk_ε m hm_ge
    have hcyl_le : ∀ k, ∏ l ∈ Finset.range k, (∏ i, (M l i : ℝ))⁻¹ ≤
        C_root * K_low' ^ k * (b k) ^ (-δ_sum) * ∏ l ∈ Finset.range k, (b l) ^ B_sum := fun k ↦
      cylMass_le_telescope (fun i ↦ (hreg i).C_pos) hκ hb_one hM_half k
    have hpref_sub : ∀ ω', ω' ∈ φ ⁻¹' Metric.ball (φ ω) r → ∀ l < m, ω' l = ω l := fun ω' hω' ↦
      hsep_coding ω ω' m ((Metric.mem_ball.mp hω').trans_le
        (hm_high.trans (by linarith [inv_pos.mpr (hb_pos m)])))
    rw [Measure.map_apply hφ_meas Metric.isOpen_ball.measurableSet]
    by_cases hsubcase : (b m) ^ (-τ_min) ≤ r
    · have hlogC0_m : Real.log C_root / Real.log (b m) ≤ ε :=
        (div_le_div_of_nonneg_right
          (Real.log_le_log hC_root_pos (le_mul_of_one_le_right hC_root_pos.le hKup_ge_one))
          (Real.log_pos (hb_one m)).le).trans hlogC_m.le
      have hK0_m : ((m : ℝ) / Real.log (b m)) * Real.log K_low' ≤ ε :=
        (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by push_cast; linarith) (Real.log_pos (hb_one m)).le)
          (Real.log_nonneg hKlow_ge_one)).trans hK_m.le
      have hd_le : τ_min * d ≤ δ_sum - α * B_sum := by
        obtain ⟨i_min, _, hi_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty τ
        have hfilt : Finset.univ.filter (fun j ↦ τ j < τ i_min) = ∅ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
            not_lt]
          rw [← hi_min]; exact hτ_min_le j
        have hle := liminfDimFormula_le δ τ α i_min
        rw [liminfDimTerm_eq_lt, hfilt, Finset.sum_empty, add_zero, ← hi_min, one_div,
          le_inv_mul_iff₀ hτ_min_pos] at hle
        linarith
      calc ν_sym (φ ⁻¹' Metric.ball (φ ω) r)
          ≤ ν_sym {ω' | ∀ l < m, ω' l = ω l} := measure_mono hpref_sub
        _ = ENNReal.ofReal (∏ l ∈ Finset.range m, (∏ i, (M l i : ℝ))⁻¹) := hν_pref ω m
        _ ≤ ENNReal.ofReal (C_root * K_low' ^ m * (b m) ^ (-δ_sum) *
              ∏ l ∈ Finset.range m, (b l) ^ B_sum) := ENNReal.ofReal_le_ofReal (hcyl_le m)
        _ ≤ ENNReal.ofReal (r ^ s) := ENNReal.ofReal_le_ofReal
            (subcase1_cylMass_le_rpow (hb_one m) hb_pos hC_root_pos hKlow_ge_one hB_nn hs_pos.le
              hsubcase hd_le (by simp only [ε]; ring_nf; linarith) hε_pos hα_m.le hlogC0_m hK0_m)
    · push Not at hsubcase
      let S_fin : ∀ i, Finset (Fin (M m i)) := fun i ↦
        Finset.univ.filter fun a ↦ childCoord m i (node m ω i) a ∈ Metric.ball (φ ω i) (5 * r)
      have hsub_step : φ ⁻¹' Metric.ball (φ ω) r ⊆
          {ω' | (∀ l < m, ω' l = ω l) ∧ ∀ i, ω' m i ∈ S_fin i} := fun ω' hω' ↦ by
        have hpref := hpref_sub ω' hω'
        refine ⟨hpref, fun i ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Metric.mem_ball.mpr ?_⟩⟩
        rw [show childCoord m i (node m ω i) (ω' m i) = node (m + 1) ω' i by
          rw [hnode_succ, hnode_eq_of_lt m ω ω' hpref]]
        have hd1 : dist (node (m + 1) ω' i) (φ ω' i) < 4 * r := by
          rw [dist_comm]
          have h1 : dist (φ ω' i) (node (m + 1) ω' i) < (1 / 6) * (b (m + 1))⁻¹ :=
            (hφ_dist ω' (m + 1) i).trans_lt (by linarith [hsep_rad (m + 1) i])
          linarith [inv_pos.mpr (hb_pos (m + 1))]
        have hd2 : dist (φ ω' i) (φ ω i) < r :=
          (dist_le_pi_dist (φ ω') (φ ω) i).trans_lt (Metric.mem_ball.mp hω')
        linarith [dist_triangle (node (m + 1) ω' i) (φ ω' i) (φ ω i)]
      set t : ℝ := -Real.log r / Real.log (b m)
      have hprod_S : ∏ i, ((S_fin i).card : ℝ) ≤
          K_up * (b (m + 1)) ^ δ_sum * (b m) ^ (-(∑ i, max t (τ i) * δ i)) := by
        calc ∏ i, ((S_fin i).card : ℝ)
            ≤ ∏ i, ((C i) ^ 2 * (15 : ℝ) ^ (δ i)) * (b (m + 1)) ^ (δ i) *
                (b m) ^ (-(max t (τ i) * δ i)) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun i _ ↦
                subcase2_coord_card_le (hreg i) (hb_one m) (hb_one (m + 1)) hr_pos (hτ_min_le i)
                  hm_low hsubcase (hP_cov (m + 1) i).1 (hcov_rad1 m i) (hhor1 m i)
                  (hchild_inj m i (node m ω i)) (fun a ↦ (hchild_mem m i (node m ω i) a).1)
                  (hM_le_ncard m i (node m ω i)) (S_fin i) (fun a ha ↦ (Finset.mem_filter.mp ha).2)
          _ = K_up * (∏ i, (b (m + 1)) ^ (δ i)) * ∏ i, (b m) ^ (-(max t (τ i) * δ i)) := by
              rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
          _ = K_up * (b (m + 1)) ^ δ_sum * (b m) ^ (-(∑ i, max t (τ i) * δ i)) := by
              rw [← Real.rpow_sum_of_pos (hb_pos (m + 1)), ← Real.rpow_sum_of_pos (hb_pos m),
                Finset.sum_neg_distrib]
      have hmul_le : (∏ l ∈ Finset.range (m + 1), (∏ i, (M l i : ℝ))⁻¹) *
          (∏ i, ((S_fin i).card : ℝ)) ≤
          (C_root * K_up) * K_low' ^ (m + 1) * (b m) ^ (-(∑ i, max t (τ i) * δ i)) *
            ∏ l ∈ Finset.range (m + 1), (b l) ^ B_sum := by
        have h1 := mul_le_mul (hcyl_le (m + 1)) hprod_S
          (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
          (mul_nonneg (mul_nonneg (mul_nonneg hC_root_pos.le (pow_nonneg (by linarith) _))
            (Real.rpow_nonneg (hb_pos (m + 1)).le _))
            (Finset.prod_nonneg fun l _ ↦ Real.rpow_nonneg (hb_pos l).le _))
        refine h1.trans_eq ?_
        have hcancel : (b (m + 1)) ^ (-δ_sum) * (b (m + 1)) ^ δ_sum = 1 := by
          rw [← Real.rpow_add (hb_pos (m + 1)), neg_add_cancel, Real.rpow_zero]
        have hre : C_root * K_low' ^ (m + 1) * (b (m + 1)) ^ (-δ_sum) *
            (∏ l ∈ Finset.range (m + 1), (b l) ^ B_sum) *
            (K_up * (b (m + 1)) ^ δ_sum * (b m) ^ (-(∑ i, max t (τ i) * δ i))) =
            (C_root * K_up) * K_low' ^ (m + 1) * (b m) ^ (-(∑ i, max t (τ i) * δ i)) *
              (∏ l ∈ Finset.range (m + 1), (b l) ^ B_sum) *
              ((b (m + 1)) ^ (-δ_sum) * (b (m + 1)) ^ δ_sum) := by ring
        rw [hre, hcancel, mul_one]
      exact (measure_mono hsub_step).trans
        ((hν_step ω m S_fin).trans_le ((ENNReal.ofReal_le_ofReal hmul_le).trans
          (ENNReal.ofReal_le_ofReal (subcase2_ball_mass_le_rpow
            (fun i ↦ (hreg i).nonneg_dim) (fun i ↦ (hτ_gt i).le) hα_nn (hb_one m) hb_pos
            hC_root_pos hKup_pos hKlow_ge_one hr_pos hsubcase hε_pos
            (by simp only [ε]; ring_nf; linarith) hs_lt hα_m.le hlogC_m.le hK_m.le))))
  · push Not at hs_pos
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r ⟨hr0, hr1⟩
    have huniv : ν Set.univ = ENNReal.ofReal 1 := by
      rw [Measure.map_apply hφ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ,
        ENNReal.ofReal_one]
    exact (measure_mono (Set.subset_univ _)).trans
      (huniv.trans_le (ENNReal.ofReal_le_ofReal
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0 hr1.le hs_pos)))

end CantorConstruction

end Papers.arxiv_2309_13338
