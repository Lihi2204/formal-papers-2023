module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daylen K. Thimm, "Most Iterations of
   Projections Converge", arXiv:2311.04663, https://arxiv.org/abs/2311.04663. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.LowerPorosity
public import Papers.arxiv_2311_04663.Defs
public import Papers.arxiv_2311_04663.GaugeFunction
public import Papers.arxiv_2311_04663.GreedyPartition

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# $\phi$-Porosity of $\mathcal{A}_{N,M}$ and Co-$\sigma$-$\phi$-Porosity of Quasi-Normal Sequences

This module establishes the main metric-porosity and Baire-category results of Section 2.2 of
`arXiv:2311.04663`:
- each small-sum set $\mathcal{A}_{N,M}$ is $\phi$-lower porous with respect to the implicit gauge
  $\phi$ defined by $\phi^{-1}(t) = t^{1/t}$;
- for every alphabet size $N \ge 2$, the set $\mathcal{N}$ of quasi-normal sequences is
  co-$\sigma$-$\phi$-lower porous in $\{0, \dots, N-1\}^{\mathbb{N}}$;
- consequently, $\mathcal{N}$ belongs to the residual filter, contains a dense $G_\delta$ subset,
  and is nonempty.

## Main declarations

- `isPhiLowerPorous_smallSumSet`: $\phi$-lower porosity of `smallSumSet N N M` for $2 \le N$ and
  every $M \in \mathbb{N}$.
- `isCoSigmaPhiLowerPorous_quasiNormalSet`: co-$\sigma$-$\phi$-lower porosity of `quasiNormalSet N`
  for $2 \le N$.
- `residual_quasiNormalSet`: `quasiNormalSet N ∈ residual (SeqSpace N)` for $2 \le N$.
- `exists_isGδ_dense_quasiNormalSet`: existence of a dense $G_\delta$ subset of `quasiNormalSet N`
  for $2 \le N$.
- `quasiNormalSet_nonempty`: nonemptiness of `quasiNormalSet N` for $2 \le N$.

## Source correspondence

- `arXiv:2311.04663`, Section 2.2 (`\label{lem:AM_phi_porous}`, and its Baire category corollary).

## Formalization Notes

None.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2311_04663

/-! ### Auxiliary Analytical and Harmonic-Block Estimates -/

private lemma one_div_mul_log_le_sum_range {a n : ℝ} (ha : 0 < a) (hn : 0 < n) (K : ℕ) :
    (1 / n) * Real.log ((a + (K : ℝ) * n) / a) ≤
      ∑ t ∈ Finset.range K, 1 / (a + (t : ℝ) * n) := by
  have hstep : ∀ t : ℕ,
      Real.log (a + ((t + 1 : ℕ) : ℝ) * n) - Real.log (a + (t : ℝ) * n) ≤
        n / (a + (t : ℝ) * n) := by
    intro t
    have hx : 0 < a + (t : ℝ) * n := by positivity
    have hy : 0 < a + ((t + 1 : ℕ) : ℝ) * n := by positivity
    rw [← Real.log_div hy.ne' hx.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hy hx)).trans_eq ?_
    have hy_eq : a + ((t + 1 : ℕ) : ℝ) * n = (a + (t : ℝ) * n) + n := by
      push_cast
      ring
    rw [hy_eq]
    field_simp [hx.ne']
    ring
  have hsum :
      ∑ t ∈ Finset.range K,
        (Real.log (a + ((t + 1 : ℕ) : ℝ) * n) - Real.log (a + (t : ℝ) * n)) ≤
      ∑ t ∈ Finset.range K, n / (a + (t : ℝ) * n) :=
    Finset.sum_le_sum fun t _ ↦ hstep t
  rw [Finset.sum_range_sub (fun t : ℕ ↦ Real.log (a + (t : ℝ) * n)) K,
    Nat.cast_zero, zero_mul, add_zero,
    ← Real.log_div (by positivity) ha.ne'] at hsum
  have hrhs :
      ∑ t ∈ Finset.range K, n / (a + (t : ℝ) * n) =
        n * ∑ t ∈ Finset.range K, 1 / (a + (t : ℝ) * n) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  rw [hrhs] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / n)
  rwa [← mul_assoc, one_div_mul_cancel hn.ne', one_mul] at hmul

private lemma not_summable_one_div_add_mul (c : ℕ) {N : ℕ} (hN : 0 < N) :
    ¬ Summable (fun t : ℕ ↦ (1 : ℝ) / (((c + t * N : ℕ) : ℝ) + 1)) := by
  intro hsum
  let C : ℕ := c + N
  have hC : 0 < C := by omega
  have hharm : Summable (fun t : ℕ ↦ (1 : ℝ) / ((t : ℝ) + 1)) := by
    have hscaled :
        Summable (fun t : ℕ ↦ (C : ℝ) * ((1 : ℝ) / (((c + t * N : ℕ) : ℝ) + 1))) :=
      hsum.mul_left (C : ℝ)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun t ↦ ?_) hscaled
    have hpos1 : (0 : ℝ) < ((c + t * N : ℕ) : ℝ) + 1 := by positivity
    rw [mul_one_div, div_le_div_iff₀ (by positivity) hpos1, one_mul]
    have hnat : c + t * N + 1 ≤ C * (t + 1) := by
      dsimp [C]
      nlinarith
    have hreal : ((c + t * N + 1 : ℕ) : ℝ) ≤ ((C * (t + 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hreal ⊢
    linarith
  have hnat : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) := by
    rw [← summable_nat_add_iff 1]
    refine hharm.congr fun t ↦ ?_
    push_cast
    ring
  exact Real.not_summable_one_div_natCast hnat

private lemma fillWithZeroAndCycle_not_mem_smallSumSet {N : ℕ} (hN : 2 ≤ N) (M : ℕ)
    (x : SeqSpace N) (j : ℕ) :
    fillWithZeroAndCycle (by omega : 0 < N) x j ∈ (smallSumSet N N M)ᶜ := by
  have hNpos : 0 < N := by omega
  let y : SeqSpace N := fillWithZeroAndCycle hNpos x j
  let r' : ℕ → ℕ := fun t ↦ j + N + t * N
  have hr' : IsAdmissiblePartition N r' := by
    intro t
    dsimp [r']
    have hmul : (t + 1) * N = t * N + N := Nat.succ_mul t N
    omega
  have hfull : ∀ t : ℕ, HasFullBlockAt N y (r' t) :=
    fun t ↦ hasFullBlockAt_cycle_of_prefix_eq hNpos (fun _ _ ↦ rfl)
  have hns : ¬ Summable (fun t : ℕ ↦ (1 : ℝ) / ((r' t : ℝ) + 1)) :=
    not_summable_one_div_add_mul (j + N) hNpos
  have hns_greedy : ¬ Summable (fun k : ℕ ↦ (1 : ℝ) / ((greedyPart N y k : ℝ) + 1)) :=
    not_summable_one_div_greedyPart hNpos hr' hfull hns
  intro hy
  exact hns_greedy (mem_smallSumSet_iff.mp hy).2.1

private lemma neg_logb_two_gt_of_lt_half_pow {ε : ℝ} {k : ℕ} (hε0 : 0 < ε)
    (hεk : ε < (1 / 2 : ℝ) ^ k) :
    (k : ℝ) < -Real.logb 2 ε := by
  have hpow : (1 / 2 : ℝ) ^ k = (2 : ℝ) ^ (-(k : ℝ)) := by
    rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
  rw [hpow] at hεk
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hε0 hεk
  rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
  linarith

private lemma two_pow_neg_floor_add_one_lt {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (1 / 2 : ℝ) ^ (Nat.floor (-Real.logb 2 ε) + 1) < ε := by
  have hlog_neg : Real.logb 2 ε < 0 := Real.logb_neg (by norm_num) hε0 hε1
  have hj_gt : -Real.logb 2 ε < ((Nat.floor (-Real.logb 2 ε) + 1 : ℕ) : ℝ) := by
    push_cast
    exact Nat.lt_floor_add_one _
  have h1 :
      (2 : ℝ) ^ (-((Nat.floor (-Real.logb 2 ε) + 1 : ℕ) : ℝ)) < (2 : ℝ) ^ (Real.logb 2 ε) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  rw [Real.rpow_logb (by norm_num) (by norm_num) hε0,
    Real.rpow_neg (by norm_num), Real.rpow_natCast] at h1
  simpa only [one_div, inv_pow] using h1

private lemma log_nat_le_log_add_one (M : ℕ) :
    Real.log (M : ℕ) ≤ Real.log ((M : ℝ) + 1) := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  · have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    exact Real.log_le_log hMpos (by linarith)

private lemma disjoint_ball_smallSumSet_of_small_scale {N : ℕ} (hN : 2 ≤ N) (M : ℕ)
    {x : SeqSpace N} (hx : x ∈ smallSumSet N N M) {ε : ℝ} (hε0 : 0 < ε)
    (hεM : ε < 1 / (8 * ((M : ℝ) + 1)))
    (hεN : ε < (1 / 2 : ℝ) ^ (3 * N + 1)) :
    ∃ y ∈ (smallSumSet N N M)ᶜ,
      0 < dist x y ∧ dist x y ≤ ε ∧
      Disjoint (Metric.ball y (gaugeInv ((1 / 2 : ℝ) * ε))) (smallSumSet N N M) := by
  have hNpos : 0 < N := by omega
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hε_lt_pow7 : ε < (1 / 2 : ℝ) ^ (7 : ℕ) := by
    refine hεN.trans_le ?_
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hε1 : ε < 1 := hε_lt_pow7.trans (by norm_num)
  let Lε : ℝ := -Real.logb 2 ε
  have hL_gt_N : ((3 * N + 1 : ℕ) : ℝ) < Lε := neg_logb_two_gt_of_lt_half_pow hε0 hεN
  push_cast at hL_gt_N
  have hL_gt_7 : (7 : ℝ) < Lε := by linarith
  let j : ℕ := Nat.floor Lε + 1
  have hj_le : (j : ℝ) ≤ Lε + 1 := by
    push_cast [j]
    linarith [Nat.floor_le (by linarith : 0 ≤ Lε)]
  let y : SeqSpace N := fillWithZeroAndCycle hNpos x j
  have hy_compl : y ∈ (smallSumSet N N M)ᶜ := fillWithZeroAndCycle_not_mem_smallSumSet hN M x j
  have hdist_xy_pos : 0 < dist x y :=
    dist_pos.mpr fun hxy ↦ hy_compl (hxy ▸ hx)
  have hdist_xy_lt : dist x y < ε := by
    rw [dist_comm]
    exact (dist_fillWithZeroAndCycle_le hNpos x j).trans_lt (two_pow_neg_floor_add_one_lt hε0 hε1)
  have hinv_eps_gt_N : ((2 ^ (3 * N + 1) : ℕ) : ℝ) < 1 / ε := by
    have hpow : (1 / 2 : ℝ) ^ (3 * N + 1) = 1 / ((2 ^ (3 * N + 1) : ℕ) : ℝ) := by
      push_cast
      rw [one_div, inv_pow, one_div]
    rw [hpow] at hεN
    simpa only [one_div_one_div] using one_div_lt_one_div_of_lt hε0 hεN
  have hinv_eps_gt_M : 8 * ((M : ℝ) + 1) < 1 / ε := by
    simpa only [one_div_one_div] using one_div_lt_one_div_of_lt hε0 hεM
  let m : ℕ := Nat.floor (Lε / ε)
  have hm_gt : Lε / ε - 1 < (m : ℝ) := by
    have h := Nat.lt_floor_add_one (Lε / ε)
    linarith
  have hm_ge_j : j + 3 * N ≤ m := by
    have hpow_ge : 3 * N + 2 ≤ 2 ^ (3 * N + 1) := Nat.lt_two_pow_self
    have hpow_real : ((3 * N + 2 : ℕ) : ℝ) ≤ ((2 ^ (3 * N + 1) : ℕ) : ℝ) := by
      exact_mod_cast hpow_ge
    push_cast at hpow_real hinv_eps_gt_N
    have hprod_lt : Lε * (3 * (N : ℝ) + 2) < Lε / ε := by
      rw [div_eq_mul_inv, ← one_div]
      exact mul_lt_mul_of_pos_left (hpow_real.trans_lt hinv_eps_gt_N) (by linarith)
    have hreal_lt : ((j + 3 * N : ℕ) : ℝ) < ((m + 1 : ℕ) : ℝ) := by
      push_cast
      nlinarith
    have hnat_lt : j + 3 * N < m + 1 := by exact_mod_cast hreal_lt
    omega
  let K : ℕ := (m - (j + N)) / N
  have hK_ge : 2 ≤ K := by
    have hsub : 2 * N ≤ m - (j + N) := by omega
    exact (Nat.le_div_iff_mul_le hNpos).mpr hsub
  have hK_le_m : j + N + K * N ≤ m := by
    have hmul : K * N ≤ m - (j + N) := Nat.div_mul_le_self (m - (j + N)) N
    omega
  have hm_lt_K : m < j + 2 * N + K * N := by
    have hsub_eq : m - (j + N) + (j + N) = m := Nat.sub_add_cancel (by omega)
    have hrem : m - (j + N) < K * N + N := by
      have h1 := Nat.div_add_mod (m - (j + N)) N
      have h2 := Nat.mod_lt (m - (j + N)) hNpos
      have hKN : K * N = ((m - (j + N)) / N) * N := rfl
      have h3 : N * ((m - (j + N)) / N) = ((m - (j + N)) / N) * N := Nat.mul_comm _ _
      omega
    omega
  have hball_sub :
      Metric.ball y (gaugeInv ((1 / 2 : ℝ) * ε)) ⊆ Metric.ball y ((1 / 2 : ℝ) ^ m) := by
    refine Metric.ball_subset_ball ?_
    have hmono : gaugeInv ((1 / 2 : ℝ) * ε) ≤ gaugeInv ε :=
      strictMonoOn_gaugeInv.monotoneOn ⟨by positivity, by linarith⟩ ⟨hε0, hε1⟩ (by linarith)
    exact hmono.trans (gaugeInv_le_two_pow_neg_floor hε0 hε1)
  refine ⟨y, hy_compl, hdist_xy_pos, hdist_xy_lt.le,
    Set.disjoint_left.mpr fun z hz hzA ↦ ?_⟩
  have hz_eq : ∀ i ≤ m, z i = y i := mem_ball_piNat_iff.mp (hball_sub hz)
  obtain ⟨k₀, hk₀⟩ := exists_greedyPart_offset_eq_cycle hN (K := K) (by omega)
    (fun i hi ↦ hz_eq i (hi.trans_le hK_le_m).le)
  obtain ⟨_, hsum_z, hlt_log⟩ := mem_smallSumSet_iff.mp hzA
  let a : ℝ := (j : ℝ) + (N : ℝ) + 1
  have ha_pos : 0 < a := by positivity
  have hN_pos_real : (0 : ℝ) < (N : ℝ) := by positivity
  let S : Finset ℕ := (Finset.range K).image (fun t : ℕ ↦ k₀ + t)
  have hsum_le_tsum :
      ∑ k ∈ S, (1 : ℝ) / ((greedyPart N z k : ℝ) + 1) ≤
        ∑' k : ℕ, (1 : ℝ) / ((greedyPart N z k : ℝ) + 1) :=
    hsum_z.sum_le_tsum S (fun _ _ ↦ by positivity)
  have hsum_S :
      ∑ k ∈ S, (1 : ℝ) / ((greedyPart N z k : ℝ) + 1) =
        ∑ t ∈ Finset.range K, 1 / (a + (t : ℝ) * (N : ℝ)) := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ add_right_injective k₀ h)]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Finset.mem_range] at ht
    rw [(hk₀ t ht).2]
    dsimp [a]
    push_cast
    ring
  have hlog_le_sum :
      (1 / (N : ℝ)) * Real.log ((a + (K : ℝ) * (N : ℝ)) / a) ≤
        ∑ t ∈ Finset.range K, 1 / (a + (t : ℝ) * (N : ℝ)) :=
    one_div_mul_log_le_sum_range ha_pos hN_pos_real K
  have hL_pos : 0 < Lε := by
    change 0 < -Real.logb 2 ε
    linarith
  have hdiv_gt : Lε / ε > 8 * ((M : ℝ) + 1) * Lε := by
    rw [div_eq_mul_inv, ← one_div, mul_comm Lε (1 / ε)]
    exact mul_lt_mul_of_pos_right hinv_eps_gt_M hL_pos
  have hm_gt_prod :
      ((M : ℝ) + 1) * a + (N : ℝ) < (m : ℝ) := by
    have ha_lt : a < 2 * Lε + 1 := by
      dsimp [a]
      linarith
    have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    have hN_lt_M : (N : ℝ) < ((M : ℝ) + 1) * Lε := by
      have h1 : (N : ℝ) < Lε := by linarith
      have h2 : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith
      nlinarith
    nlinarith
  have hm_le_num : (m : ℝ) ≤ a + (K : ℝ) * (N : ℝ) + (N : ℝ) := by
    have hnat_le : m ≤ j + 2 * N + K * N := Nat.le_of_lt hm_lt_K
    have hreal_le : (m : ℝ) ≤ ((j + 2 * N + K * N : ℕ) : ℝ) := by exact_mod_cast hnat_le
    dsimp [a]
    push_cast at hreal_le ⊢
    linarith
  have hnum_gt : (M : ℝ) + 1 < (a + (K : ℝ) * (N : ℝ)) / a := by
    rw [lt_div_iff₀ ha_pos]
    linarith
  have hlog_gt :
      (1 / (N : ℝ)) * Real.log (M : ℕ) <
        (1 / (N : ℝ)) * Real.log ((a + (K : ℝ) * (N : ℝ)) / a) := by
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    exact (log_nat_le_log_add_one M).trans_lt (Real.log_lt_log (by positivity) hnum_gt)
  linarith

/-! ### Main Porosity and Baire Category Theorems -/

/-- For every alphabet size $N \ge 2$ and every $M \in \mathbb{N}$, the small-sum set
$\mathcal{A}_{N,M}$ is $\phi$-lower porous in `SeqSpace N` with respect to `gauge`. -/
theorem isPhiLowerPorous_smallSumSet {N : ℕ} (hN : 2 ≤ N) (M : ℕ) :
    Metric.IsPhiLowerPorous gauge (smallSumSet N N M) := by
  intro x hx
  rw [Metric.isPhiLowerPorousAt_iff_of_concave hx (η := 1 / 27) (Mφ := 1 / 3)
    (φInv := gaugeInv) (by norm_num) (by norm_num)
    (fun _ ht ↦ gauge_pos ht) strictMonoOn_gauge concaveOn_gauge tendsto_gauge_zero
    gauge_mapsTo_third bijOn_gaugeInv_third.mapsTo
    (fun _ hs ↦ gauge_gaugeInv ⟨hs.1, hs.2.trans (by norm_num)⟩)
    (fun _ ht ↦ gaugeInv_gauge ⟨ht.1, ht.2.trans (by norm_num)⟩)]
  let ε₀ : ℝ := min (1 / (8 * ((M : ℝ) + 1))) ((1 / 2 : ℝ) ^ (3 * N + 1))
  have hε₀ : 0 < ε₀ := lt_min (by positivity) (by positivity)
  refine ⟨ε₀, hε₀, 1 / 2, ⟨by norm_num, by norm_num⟩, fun ε ⟨hε0, hεlt⟩ ↦ ?_⟩
  exact disjoint_ball_smallSumSet_of_small_scale hN M hx hε0
    (hεlt.trans_le (min_le_left _ _)) (hεlt.trans_le (min_le_right _ _))

private lemma isSigmaPhiLowerPorous_union {X : Type*} [PseudoMetricSpace X] {φ : ℝ → ℝ}
    {A B : Set X} (hA : Metric.IsSigmaPhiLowerPorous φ A)
    (hB : Metric.IsSigmaPhiLowerPorous φ B) :
    Metric.IsSigmaPhiLowerPorous φ (A ∪ B) := by
  let S : ℕ → Set X := fun n ↦ Nat.casesOn n A (fun _ ↦ B)
  have hS : ∀ n : ℕ, Metric.IsSigmaPhiLowerPorous φ (S n) := by
    intro n
    cases n with
    | zero => exact hA
    | succ _ => exact hB
  refine (Metric.isSigmaPhiLowerPorous_iUnion hS).subset ?_
  rintro x (hx | hx)
  · exact Set.mem_iUnion.mpr ⟨0, hx⟩
  · exact Set.mem_iUnion.mpr ⟨1, hx⟩

/-- For every alphabet size $N \ge 2$, the set $\mathcal{N}$ of quasi-normal sequences is
co-$\sigma$-$\phi$-lower porous in `SeqSpace N` with respect to `gauge`. -/
theorem isCoSigmaPhiLowerPorous_quasiNormalSet {N : ℕ} (hN : 2 ≤ N) :
    Metric.IsCoSigmaPhiLowerPorous gauge (quasiNormalSet N) := by
  rw [Metric.isCoSigmaPhiLowerPorous_iff]
  have hA : Metric.IsSigmaPhiLowerPorous gauge (⋃ M : ℕ, smallSumSet N N M) :=
    Metric.isSigmaPhiLowerPorous_iUnion fun M ↦
      (isPhiLowerPorous_smallSumSet hN M).isSigmaPhiLowerPorous
  have hB : Metric.IsSigmaPhiLowerPorous gauge (⋃ k : ℕ, shortGreedySet N N k) :=
    Metric.isSigmaPhiLowerPorous_iUnion fun k ↦
      ((isLowerPorous_shortGreedySet hN k).isPhiLowerPorous (η := 1 / 27) (by norm_num)
        (fun _ ht ↦ gauge_pos ht) strictMonoOn_gauge.monotoneOn concaveOn_gauge
        tendsto_gauge_zero).isSigmaPhiLowerPorous
  exact (isSigmaPhiLowerPorous_union hA hB).subset (compl_quasiNormalSet_subset_top (by omega))

/-- For every $N \ge 2$, the set of quasi-normal sequences belongs to the residual filter on
`SeqSpace N`. -/
theorem residual_quasiNormalSet {N : ℕ} (hN : 2 ≤ N) :
    quasiNormalSet N ∈ residual (SeqSpace N) :=
  (isCoSigmaPhiLowerPorous_quasiNormalSet hN).residual (η := 1)
    (fun _ ht ↦ le_of_eq (gauge_of_not_mem_Ioo ht))

/-- For every $N \ge 2$, the set of quasi-normal sequences contains a dense $G_\delta$ subset of
`SeqSpace N`. -/
theorem exists_isGδ_dense_quasiNormalSet {N : ℕ} (hN : 2 ≤ N) :
    ∃ G ⊆ quasiNormalSet N, IsGδ G ∧ Dense G := by
  have hbaire : BaireSpace (SeqSpace N) := baireSpace_seqSpace N
  exact (isCoSigmaPhiLowerPorous_quasiNormalSet hN).exists_isGδ_dense (η := 1)
    (fun _ ht ↦ le_of_eq (gauge_of_not_mem_Ioo ht))

/-- For every $N \ge 2$, the set of quasi-normal sequences in `SeqSpace N` is nonempty. -/
theorem quasiNormalSet_nonempty {N : ℕ} (hN : 2 ≤ N) :
    (quasiNormalSet N).Nonempty := by
  have hNpos : 0 < N := by omega
  let x : SeqSpace N := fun i ↦ ⟨i % N, Nat.mod_lt i hNpos⟩
  refine ⟨x, ?_⟩
  rw [mem_quasiNormalSet_iff]
  refine IsQuasiPeriodic.isQuasiNormal ⟨N, hNpos, fun k a ↦ ?_⟩
  let i : ℕ := (N + a.val - k % N) % N
  refine ⟨i, Nat.mod_lt _ hNpos, Fin.ext ?_⟩
  dsimp [x, i]
  have hk_lt : k % N < N := Nat.mod_lt k hNpos
  have ha_lt : a.val < N := a.isLt
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hk_div : k + (N + a.val - k % N) = N * (k / N) + (a.val + N) := by
    have hmod := Nat.div_add_mod k N
    omega
  rw [hk_div, Nat.mul_add_mod, Nat.add_mod_right, Nat.mod_eq_of_lt ha_lt]

end Papers.arxiv_2311_04663
