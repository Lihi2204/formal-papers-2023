module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Frieze, Wesley Pegden, "The Bright
   Side of Simple Heuristics for the TSP", arXiv:2310.03222, https://arxiv.org/abs/2310.03222v1,
   DOI: https://doi.org/10.37236/12651. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03222.Defs
public import Papers.arxiv_2310_03222.Greedy

/-!
# Worst-Case Upper Bound for Nearest-Neighbor and Greedy TSP Heuristics

Formalization of the deterministic worst-case `O(n ^ (1 - 1 / d))` tour-length upper bound for both
the Nearest-Neighbor and Greedy Traveling Salesperson heuristics on metrically bounded `d`-Ahlfors
regular spaces (`1 < d`) for `arXiv:2310.03222v1` (*"The Bright Side of Simple Heuristics for the
TSP"* by Alan Frieze and Wesley Pegden).

Following `main.tex:219-248`, the proof proceeds in four stages:
1. **Center-excluding ball families (`IsStarBallFamily`)**: abstracting property `(\star)`
   (`main.tex:224`), any distinct centers `c i, c j` lie at distance at least `min (r i) (r j)`
   (`IsStarBallFamily.min_le_dist`), instantiated for both Nearest-Neighbor tours
   (`IsNearestNeighborTour.isStarBallFamily`) and Greedy tours (`IsGreedyTour.isStarBallFamily`).
2. **Dyadic shells and half-radius ball packing (`dyadicShell`, `card_dyadicShell_le`)**:
   partitioning indices by `Δ / 2 ^ k < r i ≤ Δ / 2 ^ (k - 1)` (`Δ = Metric.diam univ`), the
   rescaled balls of radius `Δ / 2 ^ (k + 1)` in shell `k` are pairwise disjoint
   (`pairwiseDisjoint_half_balls_dyadicShell`), yielding the Ahlfors packing bound
   `\eqref{e.ballbound}` (`card_dyadicShell_le`).
3. **Dyadic geometric-series summation (`sum_radii_le_of_isStarBallFamily`)**: splitting at scale
   `Δ / 2 ^ k₀` with `m ^ (1 / d) ≤ 2 ^ k₀ ≤ 2 * m ^ (1 / d)` and summing the `2 ^ (k * (d - 1))`
   shell bounds over `1 ≤ k ≤ k₀` yields `∑ i, r i ≤ C_star * m ^ (1 - 1 / d)` for `1 < d`.
4. **Main heuristic upper bounds (`theorem2_heuristics_upper_bound`,
   `theorem2_heuristics_upper_bound_ahlfors`)**: bounding both universal tour lengths and tour
   existence for Nearest-Neighbor and Greedy heuristics on `IsDiamAhlforsRegular` and canonical
   `MeasureTheory.IsAhlforsRegular` spaces.

## Main declarations

* `Papers.arxiv_2310_03222.IsStarBallFamily`,
  `Papers.arxiv_2310_03222.IsStarBallFamily.min_le_dist`,
  `Papers.arxiv_2310_03222.IsNearestNeighborTour.isStarBallFamily`,
  `Papers.arxiv_2310_03222.IsGreedyTour.isStarBallFamily`
* `Papers.arxiv_2310_03222.dyadicShell`,
  `Papers.arxiv_2310_03222.pairwiseDisjoint_half_balls_dyadicShell`,
  `Papers.arxiv_2310_03222.card_dyadicShell_le`
* `Papers.arxiv_2310_03222.sum_radii_le_of_isStarBallFamily`
* `Papers.arxiv_2310_03222.theorem2_heuristics_upper_bound`,
  `Papers.arxiv_2310_03222.theorem2_heuristics_upper_bound_ahlfors`

## Source correspondence

* `main.tex:219-225` (`arXiv:2310.03222v1`): `IsStarBallFamily`, `IsStarBallFamily.min_le_dist`,
  `IsNearestNeighborTour.isStarBallFamily`, `IsGreedyTour.isStarBallFamily`.
* `\eqref{e.ballbound}` (`main.tex:230-236`, `arXiv:2310.03222v1`): `dyadicShell`,
  `pairwiseDisjoint_half_balls_dyadicShell`, `card_dyadicShell_le`.
* `\label{t.NN}` (`main.tex:172-174, 212-248`, `arXiv:2310.03222v1`):
  `sum_radii_le_of_isStarBallFamily`, `theorem2_heuristics_upper_bound`,
  `theorem2_heuristics_upper_bound_ahlfors`.

## Formalization Notes

Two standing hypotheses used in the proof of `\label{t.NN}` (`main.tex:212-248` on
`arXiv:2310.03222v1`) are omitted from the formal display of `\label{t.NN}` (`main.tex:172-174`):
1. **`1 < d`**: stated in the abstract and surrounding prose (`main.tex:148, 156, 243`) and used in
   the geometric-series bound with factor `1 / (2 ^ (d - 1) - 1)` (`main.tex:240`).
2. **`[IsFiniteMeasure μ]`**: used in `\eqref{e.ballbound}` (`main.tex:233-235`) when bounding the
   cardinality of a pairwise-disjoint family of half-radius balls via `μ Set.univ < ⊤` (under the
   open-ball diameter-range condition `\eqref{e.ahlfors}` alone, `μ Set.univ` could otherwise be
   `⊤` at radius `r = diam univ`; under canonical closed-ball `MeasureTheory.IsAhlforsRegular d μ`
   on a bounded space, `IsFiniteMeasure μ` holds automatically, as established in
   `theorem2_heuristics_upper_bound_ahlfors`).

All results are proved under standard Lean axioms.
-/

public section

open Finset MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2310_03222

/-! ### 1. Center-Excluding Ball Families -/

section StarBallFamily

/-- A family of open balls with centers `c : ι → M` and radii `r : ι → ℝ` satisfies the
center-exclusion property if for every pair of distinct indices `i ≠ j`, either `c j` does not lie
in `Metric.ball (c i) (r i)` or `c i` does not lie in `Metric.ball (c j) (r j)`. -/
def IsStarBallFamily {M : Type*} [PseudoMetricSpace M] {ι : Type*} (c : ι → M) (r : ι → ℝ) :
    Prop :=
  ∀ ⦃i j : ι⦄, i ≠ j → c j ∉ Metric.ball (c i) (r i) ∨ c i ∉ Metric.ball (c j) (r j)

/-- Definitional unfolding of `IsStarBallFamily`. -/
theorem isStarBallFamily_def {M : Type*} [PseudoMetricSpace M] {ι : Type*}
    (c : ι → M) (r : ι → ℝ) :
    IsStarBallFamily c r =
      (∀ ⦃i j : ι⦄, i ≠ j → c j ∉ Metric.ball (c i) (r i) ∨ c i ∉ Metric.ball (c j) (r j)) := by
  rfl

/-- Logical characterization of `IsStarBallFamily`. -/
@[simp, grind =]
theorem isStarBallFamily_iff {M : Type*} [PseudoMetricSpace M] {ι : Type*}
    {c : ι → M} {r : ι → ℝ} :
    IsStarBallFamily c r ↔
      ∀ ⦃i j : ι⦄, i ≠ j → c j ∉ Metric.ball (c i) (r i) ∨ c i ∉ Metric.ball (c j) (r j) := by
  rfl

/-- Distinct centers in an `IsStarBallFamily` are separated by at least the minimum of their two
radii. -/
theorem IsStarBallFamily.min_le_dist {M : Type*} [PseudoMetricSpace M] {ι : Type*}
    {c : ι → M} {r : ι → ℝ} (h : IsStarBallFamily c r) {i j : ι} (hij : i ≠ j) :
    min (r i) (r j) ≤ dist (c i) (c j) := by
  rcases isStarBallFamily_iff.mp h hij with hi | hj
  · rw [Metric.mem_ball, dist_comm, not_lt] at hi
    exact (min_le_left _ _).trans hi
  · rw [Metric.mem_ball, not_lt] at hj
    exact (min_le_right _ _).trans hj

/-- Pulling back an `IsStarBallFamily` along an injective index map preserves the center-exclusion
property. -/
theorem IsStarBallFamily.comp_injective {M : Type*} [PseudoMetricSpace M] {ι ι' : Type*}
    {c : ι → M} {r : ι → ℝ} (h : IsStarBallFamily c r) {f : ι' → ι} (hf : Function.Injective f) :
    IsStarBallFamily (c ∘ f) (r ∘ f) := by
  rw [isStarBallFamily_iff]
  intro i j hij
  exact isStarBallFamily_iff.mp h (hf.ne hij)

/-- The first `n - 1` step balls of any Nearest-Neighbor tour form an `IsStarBallFamily`. -/
theorem IsNearestNeighborTour.isStarBallFamily {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    {pts : Fin n → M} {σ : Equiv.Perm (Fin n)} (hnn : IsNearestNeighborTour pts σ) :
    IsStarBallFamily (fun i : Fin (n - 1) ↦ pts (σ ⟨i.1, by omega⟩))
      (fun i : Fin (n - 1) ↦
        dist (pts (σ ⟨i.1, by omega⟩)) (pts (σ (cyclicSucc ⟨i.1, by omega⟩)))) := by
  rw [isStarBallFamily_iff]
  intro i j hij
  exact hnn.star_property hij

/-- All `n` step balls of any Greedy tour on `n ≥ 3` points form an `IsStarBallFamily`. -/
theorem IsGreedyTour.isStarBallFamily {M : Type*} [PseudoMetricSpace M] {n : ℕ} (hn : 3 ≤ n)
    {pts : Fin n → M} {σ : Equiv.Perm (Fin n)} (hgr : IsGreedyTour pts σ) :
    IsStarBallFamily (fun i : Fin n ↦ pts (σ i))
      (fun i : Fin n ↦ dist (pts (σ i)) (pts (σ (cyclicSucc i)))) := by
  rw [isStarBallFamily_iff]
  intro i j hij
  exact hgr.star_property hn hij

end StarBallFamily

/-! ### 2. Dyadic Shells and Half-Radius Ball Packing -/

section DyadicShells

/-- The `k`-th dyadic shell of indices `i : ι` whose radius `r i` satisfies
`Δ / 2 ^ k < r i ≤ Δ / 2 ^ (k - 1)`. -/
noncomputable def dyadicShell {ι : Type*} [Fintype ι] (Δ : ℝ) (r : ι → ℝ) (k : ℕ) : Finset ι := by
  classical
  exact Finset.univ.filter fun i ↦ Δ / (2 : ℝ) ^ k < r i ∧ r i ≤ Δ / (2 : ℝ) ^ (k - 1)

/-- Membership characterization for `dyadicShell`. -/
@[simp, grind =]
theorem mem_dyadicShell {ι : Type*} [Fintype ι] {Δ : ℝ} {r : ι → ℝ} {k : ℕ} {i : ι} :
    i ∈ dyadicShell Δ r k ↔ Δ / (2 : ℝ) ^ k < r i ∧ r i ≤ Δ / (2 : ℝ) ^ (k - 1) := by
  classical
  simp only [dyadicShell, Finset.mem_filter, Finset.mem_univ, true_and]

/-- For any `IsStarBallFamily`, rescaling the balls in `dyadicShell Δ r k` to common half-shell
radius `Δ / 2 ^ (k + 1)` produces a pairwise-disjoint family of open balls. -/
theorem pairwiseDisjoint_half_balls_dyadicShell {M : Type*} [PseudoMetricSpace M]
    {ι : Type*} [Fintype ι] {c : ι → M} {r : ι → ℝ} (hstar : IsStarBallFamily c r)
    (Δ : ℝ) (k : ℕ) :
    ((dyadicShell Δ r k : Set ι)).PairwiseDisjoint
      (fun i ↦ Metric.ball (c i) (Δ / (2 : ℝ) ^ (k + 1))) := by
  intro i hi j hj hij
  rw [Finset.mem_coe, mem_dyadicShell] at hi hj
  refine Metric.ball_disjoint_ball ?_
  have hmin : Δ / (2 : ℝ) ^ k < min (r i) (r j) := lt_min hi.1 hj.1
  have hdist : min (r i) (r j) ≤ dist (c i) (c j) := hstar.min_le_dist hij
  have hsum : Δ / (2 : ℝ) ^ (k + 1) + Δ / (2 : ℝ) ^ (k + 1) = Δ / (2 : ℝ) ^ k := by
    rw [pow_succ]
    ring
  linarith

/-- Ahlfors-regularity packing bound on the cardinality of the `k`-th dyadic shell of an
`IsStarBallFamily` on a bounded nontrivial finite-measure Borel metric space. -/
theorem card_dyadicShell_le {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    [Nontrivial M] (hbd : Bornology.IsBounded (Set.univ : Set M))
    {μ : Measure M} [IsFiniteMeasure μ] {d C D : ℝ}
    (hreg : IsDiamAhlforsRegularWith μ d C D)
    {ι : Type*} [Fintype ι] {c : ι → M} {r : ι → ℝ} (hstar : IsStarBallFamily c r) (k : ℕ) :
    let Δ := Metric.diam (Set.univ : Set M)
    ((dyadicShell Δ r k).card : ℝ) ≤
      (μ.real Set.univ * (2 : ℝ) ^ d / (C * Δ ^ d)) * (2 : ℝ) ^ ((k : ℝ) * d) := by
  intro Δ
  have hΔ_pos : 0 < Δ := diam_pos_of_nontrivial_of_isBounded hbd
  let R : ℝ := Δ / (2 : ℝ) ^ (k + 1)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  have hR_pos : 0 < R := div_pos hΔ_pos hpow_pos
  have hpow_ge_one : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) :=
    one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hR_le : R ≤ Δ := div_le_self hΔ_pos.le hpow_ge_one
  have hed_eq : ENNReal.ofReal Δ = Metric.ediam (Set.univ : Set M) := by
    dsimp [Δ]
    rw [Metric.diam, ENNReal.ofReal_toReal (Metric.isBounded_iff_ediam_ne_top.mp hbd)]
  have hR_ediam : ENNReal.ofReal R ≤ Metric.ediam (Set.univ : Set M) := by
    rw [← hed_eq]
    exact ENNReal.ofReal_le_ofReal hR_le
  have hdisj := pairwiseDisjoint_half_balls_dyadicShell hstar Δ k
  have hcard := hreg.card_le_of_pairwiseDisjoint_ball (dyadicShell Δ r k) c hR_pos hR_ediam hdisj
  have hR_rpow : R ^ d = Δ ^ d / ((2 : ℝ) ^ ((k : ℝ) * d) * (2 : ℝ) ^ d) := by
    dsimp [R]
    rw [Real.div_rpow hΔ_pos.le hpow_pos.le, ← Real.rpow_natCast 2 (k + 1),
      ← Real.rpow_mul zero_le_two, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      Real.rpow_add zero_lt_two]
  have hC_ne : C ≠ 0 := hreg.C_pos.ne'
  have hΔd_ne : Δ ^ d ≠ 0 := (Real.rpow_pos_of_pos hΔ_pos d).ne'
  have h2kd_ne : (2 : ℝ) ^ ((k : ℝ) * d) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
  have h2d_ne : (2 : ℝ) ^ d ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two d).ne'
  refine hcard.trans_eq ?_
  rw [hR_rpow]
  field_simp

end DyadicShells

/-! ### 3. Dyadic Summation Bound for Center-Excluding Ball Families -/

section DyadicSummation

private lemma exists_dyadic_cutoff {d : ℝ} (hd : 0 < d) {m : ℕ} (hm : 1 ≤ m) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ (m : ℝ) ^ (1 / d) ≤ (2 : ℝ) ^ k₀ ∧
      (2 : ℝ) ^ k₀ ≤ 2 * (m : ℝ) ^ (1 / d) := by
  let a : ℝ := (m : ℝ) ^ (1 / d)
  have hm_ge_one : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have ha_ge_one : 1 ≤ a := Real.one_le_rpow hm_ge_one (by positivity)
  have ha_pos : 0 < a := zero_lt_one.trans_le ha_ge_one
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let x : ℝ := Real.log a / Real.log 2
  have hx_nonneg : 0 ≤ x := div_nonneg (Real.log_nonneg ha_ge_one) hlog2_pos.le
  let k₀ : ℕ := Nat.floor x + 1
  refine ⟨k₀, Nat.succ_le_succ (Nat.zero_le _), ?_, ?_⟩
  · have hx_le : x ≤ (k₀ : ℝ) := by dsimp [k₀]; push_cast; exact (Nat.lt_floor_add_one x).le
    have hexp := Real.exp_le_exp.mpr ((div_le_iff₀ hlog2_pos).mp hx_le)
    rwa [Real.exp_log ha_pos, mul_comm (k₀ : ℝ) (Real.log 2),
      ← Real.rpow_def_of_pos zero_lt_two, Real.rpow_natCast] at hexp
  · have hk_le : (k₀ : ℝ) ≤ x + 1 := by dsimp [k₀]; push_cast; linarith [Nat.floor_le hx_nonneg]
    have hlog_le : (k₀ : ℝ) * Real.log 2 ≤ Real.log a + Real.log 2 := by
      have h1 := mul_le_mul_of_nonneg_right hk_le hlog2_pos.le
      rwa [add_mul, div_mul_cancel₀ _ hlog2_pos.ne', one_mul] at h1
    have hexp := Real.exp_le_exp.mpr hlog_le
    rwa [mul_comm (k₀ : ℝ) (Real.log 2), ← Real.rpow_def_of_pos zero_lt_two, Real.rpow_natCast,
      Real.exp_add, Real.exp_log ha_pos, Real.exp_log zero_lt_two, mul_comm a 2] at hexp

private lemma pairwiseDisjoint_dyadicShell {ι : Type*} [Fintype ι] {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (r : ι → ℝ) {k₀ : ℕ} :
    ((Finset.Icc 1 k₀ : Set ℕ)).PairwiseDisjoint (dyadicShell Δ r) := by
  intro k₁ hk₁ k₂ hk₂ hne
  rw [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
  refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
  rw [mem_dyadicShell] at hi₁ hi₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpow : (2 : ℝ) ^ k₁ ≤ (2 : ℝ) ^ (k₂ - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    linarith [hi₁.1, hi₂.2, div_le_div_of_nonneg_left hΔ (by positivity) hpow]
  · have hpow : (2 : ℝ) ^ k₂ ≤ (2 : ℝ) ^ (k₁ - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    linarith [hi₂.1, hi₁.2, div_le_div_of_nonneg_left hΔ (by positivity) hpow]

private lemma subset_biUnion_dyadicShell {ι : Type*} [Fintype ι] [DecidableEq ι] {Δ : ℝ}
    {r : ι → ℝ} (hr_le : ∀ i, r i ≤ Δ) {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    (Finset.univ.filter fun i ↦ ¬ r i ≤ Δ / (2 : ℝ) ^ k₀) ⊆
      (Finset.Icc 1 k₀).biUnion (dyadicShell Δ r) := by
  intro i hi
  have hgt : Δ / (2 : ℝ) ^ k₀ < r i := lt_of_not_ge (Finset.mem_filter.mp hi).2
  let S : Finset ℕ := (Finset.Icc 1 k₀).filter fun k ↦ Δ / (2 : ℝ) ^ k < r i
  have hk₀_mem : k₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk₀, le_rfl⟩, hgt⟩
  let k : ℕ := S.min' ⟨k₀, hk₀_mem⟩
  rcases Finset.mem_filter.mp (Finset.min'_mem S ⟨k₀, hk₀_mem⟩) with ⟨hk_icc, hk_gt⟩
  rcases Finset.mem_Icc.mp hk_icc with ⟨hk_ge_one, hk_le_k₀⟩
  refine Finset.mem_biUnion.mpr ⟨k, hk_icc, mem_dyadicShell.mpr ⟨hk_gt, ?_⟩⟩
  by_cases hk1 : k = 1
  · simpa [hk1] using hr_le i
  · have hk_pred_icc : k - 1 ∈ Finset.Icc 1 k₀ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hnot_mem : k - 1 ∉ S := fun hmem ↦
      (lt_irrefl (k - 1)) ((by omega : k - 1 < k).trans_le (Finset.min'_le S (k - 1) hmem))
    exact le_of_not_gt fun h ↦ hnot_mem (Finset.mem_filter.mpr ⟨hk_pred_icc, h⟩)

private lemma geom_sum_mul_sub_one (q : ℝ) (n : ℕ) :
    (q - 1) * ∑ k ∈ Finset.range n, q ^ k = q ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring

/-- Dyadic summation bound for any `IsStarBallFamily` of `m ≥ 1` balls with radii in `[0, Δ]`
(`Δ = Metric.diam univ`) on a bounded nontrivial finite-measure `d`-Ahlfors regular Borel metric
space with `1 < d`. -/
theorem sum_radii_le_of_isStarBallFamily {M : Type*} [MetricSpace M]
    [MeasurableSpace M] [BorelSpace M] [Nontrivial M]
    (hbd : Bornology.IsBounded (Set.univ : Set M))
    {μ : Measure M} [IsFiniteMeasure μ] {d C D : ℝ} (hd : 1 < d)
    (hreg : IsDiamAhlforsRegularWith μ d C D)
    {m : ℕ} (hm : 1 ≤ m) {c : Fin m → M} {r : Fin m → ℝ}
    (hstar : IsStarBallFamily c r)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ Metric.diam (Set.univ : Set M)) :
    let Δ := Metric.diam (Set.univ : Set M)
    ∑ i : Fin m, r i ≤
      (Δ + 2 * Δ * (μ.real Set.univ * (2 : ℝ) ^ d / (C * Δ ^ d)) *
        (((2 : ℝ) ^ (d - 1)) ^ 2 / ((2 : ℝ) ^ (d - 1) - 1))) *
        (m : ℝ) ^ (1 - 1 / d) := by
  classical
  intro Δ
  have hd_pos : 0 < d := zero_lt_one.trans hd
  have hΔ_pos : 0 < Δ := diam_pos_of_nontrivial_of_isBounded hbd
  obtain ⟨k₀, hk₀, h2k₀_ge, h2k₀_le⟩ := exists_dyadic_cutoff hd_pos hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hm_rpow_pos : 0 < (m : ℝ) ^ (1 / d) := Real.rpow_pos_of_pos hm_pos (1 / d)
  let small : Finset (Fin m) := Finset.univ.filter fun i ↦ r i ≤ Δ / (2 : ℝ) ^ k₀
  let large : Finset (Fin m) := Finset.univ.filter fun i ↦ ¬ r i ≤ Δ / (2 : ℝ) ^ k₀
  have hsplit : ∑ i : Fin m, r i = (∑ i ∈ small, r i) + ∑ i ∈ large, r i :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ r i ≤ Δ / (2 : ℝ) ^ k₀) r).symm
  have hsmall_le : ∑ i ∈ small, r i ≤ Δ * (m : ℝ) ^ (1 - 1 / d) := by
    have h1 : ∑ i ∈ small, r i ≤ (small.card : ℝ) * (Δ / (2 : ℝ) ^ k₀) :=
      ((Finset.sum_le_sum (s := small) fun i hi ↦ (Finset.mem_filter.mp hi).2).trans_eq
        (Finset.sum_const _)).trans_eq (nsmul_eq_mul _ _)
    have hcard_le : (small.card : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (small.card_le_univ.trans_eq (Fintype.card_fin m))
    have hdiv_le : (m : ℝ) / (2 : ℝ) ^ k₀ ≤ (m : ℝ) ^ (1 - 1 / d) :=
      (div_le_div_of_nonneg_left hm_pos.le hm_rpow_pos h2k₀_ge).trans_eq
        (by rw [Real.rpow_sub hm_pos 1 (1 / d), Real.rpow_one])
    exact (h1.trans (mul_le_mul_of_nonneg_right hcard_le (by positivity))).trans
      ((by ring : (m : ℝ) * (Δ / (2 : ℝ) ^ k₀) = Δ * ((m : ℝ) / (2 : ℝ) ^ k₀)).trans_le
        (mul_le_mul_of_nonneg_left hdiv_le hΔ_pos.le))
  let K₀ : ℝ := μ.real Set.univ * (2 : ℝ) ^ d / (C * Δ ^ d)
  have hμ_nn : 0 ≤ μ.real Set.univ := by rw [Measure.real]; exact ENNReal.toReal_nonneg
  have hK₀_nn : 0 ≤ K₀ := by
    dsimp [K₀]
    exact div_nonneg (mul_nonneg hμ_nn (Real.rpow_pos_of_pos zero_lt_two d).le)
      (mul_pos hreg.C_pos (Real.rpow_pos_of_pos hΔ_pos d)).le
  let q : ℝ := (2 : ℝ) ^ (d - 1)
  have hq_gt_one : 1 < q := Real.one_lt_rpow one_lt_two (by linarith)
  have hq_sub_pos : 0 < q - 1 := sub_pos.mpr hq_gt_one
  have hq_nn : 0 ≤ q := zero_le_one.trans hq_gt_one.le
  have hlarge_le : ∑ i ∈ large, r i ≤
      2 * Δ * K₀ * (q ^ 2 / (q - 1)) * (m : ℝ) ^ (1 - 1 / d) := by
    have hsub := subset_biUnion_dyadicShell (fun i ↦ (hr i).2) hk₀
    have hbiU : ∑ i ∈ large, r i ≤
        ∑ k ∈ Finset.Icc 1 k₀, ∑ i ∈ dyadicShell Δ r k, r i :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ (hr i).1).trans_eq
        (Finset.sum_biUnion (pairwiseDisjoint_dyadicShell hΔ_pos.le r))
    have hshell : ∀ k ∈ Finset.Icc 1 k₀,
        ∑ i ∈ dyadicShell Δ r k, r i ≤ 2 * Δ * K₀ * q ^ k := by
      intro k hk_mem
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_mem).1
      have hpow_eq : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega]
        rw [pow_succ]
      have hrad_le : ∀ i ∈ dyadicShell Δ r k, r i ≤ 2 * Δ / (2 : ℝ) ^ k := by
        intro i hi
        have hi_le : r i ≤ Δ / (2 : ℝ) ^ (k - 1) := (mem_dyadicShell.mp hi).2
        refine hi_le.trans_eq ?_
        rw [hpow_eq]
        ring
      have hsum_k : ∑ i ∈ dyadicShell Δ r k, r i ≤
          ((dyadicShell Δ r k).card : ℝ) * (2 * Δ / (2 : ℝ) ^ k) := by
        calc
          ∑ i ∈ dyadicShell Δ r k, r i ≤ ∑ _i ∈ dyadicShell Δ r k, (2 * Δ / (2 : ℝ) ^ k) :=
            Finset.sum_le_sum hrad_le
          _ = ((dyadicShell Δ r k).card : ℝ) * (2 * Δ / (2 : ℝ) ^ k) := by simp
      have hcard_k := card_dyadicShell_le hbd hreg hstar k
      have h2Δ_nn : 0 ≤ 2 * Δ / (2 : ℝ) ^ k := by positivity
      have hpow_q : (2 : ℝ) ^ ((k : ℝ) * d) / (2 : ℝ) ^ k = q ^ k := by
        dsimp [q]
        rw [← Real.rpow_natCast 2 k, ← Real.rpow_sub zero_lt_two,
          show (k : ℝ) * d - (k : ℝ) = (d - 1) * (k : ℝ) by ring,
          Real.rpow_mul zero_le_two, Real.rpow_natCast]
      calc
        ∑ i ∈ dyadicShell Δ r k, r i
            ≤ (K₀ * (2 : ℝ) ^ ((k : ℝ) * d)) * (2 * Δ / (2 : ℝ) ^ k) :=
          hsum_k.trans (mul_le_mul_of_nonneg_right hcard_k h2Δ_nn)
        _ = 2 * Δ * K₀ * ((2 : ℝ) ^ ((k : ℝ) * d) / (2 : ℝ) ^ k) := by ring
        _ = 2 * Δ * K₀ * q ^ k := by rw [hpow_q]
    have hsum_shells : ∑ k ∈ Finset.Icc 1 k₀, ∑ i ∈ dyadicShell Δ r k, r i ≤
        2 * Δ * K₀ * ∑ k ∈ Finset.Icc 1 k₀, q ^ k :=
      (Finset.sum_le_sum hshell).trans_eq (Finset.mul_sum _ _ _).symm
    have hIcc_sub : Finset.Icc 1 k₀ ⊆ Finset.range (k₀ + 1) := fun k hk_mem ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk_mem).2)
    have hgeom_le : ∑ k ∈ Finset.Icc 1 k₀, q ^ k ≤ q ^ (k₀ + 1) / (q - 1) := by
      have hsub_sum := Finset.sum_le_sum_of_subset_of_nonneg hIcc_sub
        fun k _ _ ↦ pow_nonneg hq_nn k
      refine hsub_sum.trans ((le_div_iff₀' hq_sub_pos).mpr ?_)
      rw [geom_sum_mul_sub_one]; linarith
    have hqk₀_le : q ^ k₀ ≤ q * (m : ℝ) ^ (1 - 1 / d) := by
      have hqk₀_eq : q ^ k₀ = ((2 : ℝ) ^ k₀) ^ (d - 1) := by
        dsimp [q]; rw [← Real.rpow_natCast _ k₀, ← Real.rpow_mul zero_le_two, mul_comm (d - 1),
          Real.rpow_mul zero_le_two, Real.rpow_natCast]
      rw [hqk₀_eq]
      calc
        ((2 : ℝ) ^ k₀) ^ (d - 1) ≤ (2 * (m : ℝ) ^ (1 / d)) ^ (d - 1) :=
          Real.rpow_le_rpow (by positivity) h2k₀_le (by linarith)
        _ = q * ((m : ℝ) ^ (1 / d)) ^ (d - 1) := Real.mul_rpow zero_le_two hm_rpow_pos.le
        _ = q * (m : ℝ) ^ ((1 / d) * (d - 1)) := by rw [← Real.rpow_mul hm_pos.le]
        _ = q * (m : ℝ) ^ (1 - 1 / d) := by congr 2; field_simp [hd_pos.ne']
    have hqk₀_succ : q ^ (k₀ + 1) / (q - 1) ≤ (q ^ 2 / (q - 1)) * (m : ℝ) ^ (1 - 1 / d) := by
      have hnum : q ^ (k₀ + 1) ≤ q ^ 2 * (m : ℝ) ^ (1 - 1 / d) := by
        rw [pow_succ]
        exact (mul_le_mul_of_nonneg_right hqk₀_le hq_nn).trans_eq (by ring)
      exact (div_le_div_of_nonneg_right hnum hq_sub_pos.le).trans_eq (by ring)
    have h2ΔK₀_nn : 0 ≤ 2 * Δ * K₀ := mul_nonneg (by positivity) hK₀_nn
    exact (hbiU.trans hsum_shells).trans
      ((mul_le_mul_of_nonneg_left (hgeom_le.trans hqk₀_succ) h2ΔK₀_nn).trans_eq (by ring))
  rw [hsplit]
  exact (add_le_add hsmall_le hlarge_le).trans_eq (by ring)

end DyadicSummation

/-! ### 4. Main Worst-Case Upper Bounds for Nearest-Neighbor and Greedy Tours -/

section MainTheorem

private lemma sum_fin_eq_sum_sub_one_add {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℝ) :
    ∑ i : Fin n, f i =
      (∑ i : Fin (n - 1), f ⟨i.1, by omega⟩) + f ⟨n - 1, by omega⟩ := by
  cases n with
  | zero => omega
  | succ m => rw [Fin.sum_univ_castSucc]; congr 1

private lemma exists_prefix_star_tour_bound {M : Type*} [MetricSpace M]
    [MeasurableSpace M] [BorelSpace M] (hbd : Bornology.IsBounded (Set.univ : Set M))
    {μ : Measure M} [IsFiniteMeasure μ] {d : ℝ} (hd : 1 < d) (hμ : IsDiamAhlforsRegular μ d) :
    ∃ C_tot > 0, ∀ ⦃n : ℕ⦄, 3 ≤ n → ∀ (pts : Fin n → M) (σ : Equiv.Perm (Fin n)),
      IsStarBallFamily (fun i : Fin (n - 1) ↦ pts (σ ⟨i.1, by omega⟩))
        (fun i : Fin (n - 1) ↦
          dist (pts (σ ⟨i.1, by omega⟩)) (pts (σ (cyclicSucc ⟨i.1, by omega⟩)))) →
        ProbabilityTheory.cycleTourLength pts σ ≤ C_tot * (n : ℝ) ^ (1 - 1 / d) := by
  by_cases hnt : Nontrivial M
  · obtain ⟨C, D, hreg⟩ := isDiamAhlforsRegular_iff.mp hμ
    let Δ : ℝ := Metric.diam (Set.univ : Set M)
    have hΔ_pos : 0 < Δ := diam_pos_of_nontrivial_of_isBounded hbd
    let C_star : ℝ := Δ + 2 * Δ * (μ.real Set.univ * (2 : ℝ) ^ d / (C * Δ ^ d)) *
      (((2 : ℝ) ^ (d - 1)) ^ 2 / ((2 : ℝ) ^ (d - 1) - 1))
    have hq_sub_pos : 0 < (2 : ℝ) ^ (d - 1) - 1 :=
      sub_pos.mpr (Real.one_lt_rpow one_lt_two (by linarith))
    have hC_star_pos : 0 < C_star := by
      have hμ_nn : 0 ≤ μ.real Set.univ := by rw [Measure.real]; exact ENNReal.toReal_nonneg
      have hK_nn : 0 ≤ μ.real Set.univ * (2 : ℝ) ^ d / (C * Δ ^ d) :=
        div_nonneg (mul_nonneg hμ_nn (Real.rpow_pos_of_pos zero_lt_two d).le)
          (mul_pos hreg.C_pos (Real.rpow_pos_of_pos hΔ_pos d)).le
      have hterm_nn : 0 ≤ 2 * Δ * (μ.real Set.univ * (2 : ℝ) ^ d / (C * Δ ^ d)) *
          (((2 : ℝ) ^ (d - 1)) ^ 2 / ((2 : ℝ) ^ (d - 1) - 1)) :=
        mul_nonneg (mul_nonneg (by positivity) hK_nn) (div_nonneg (sq_nonneg _) hq_sub_pos.le)
      dsimp [C_star]; linarith
    refine ⟨C_star + Δ, add_pos hC_star_pos hΔ_pos, fun n hn pts σ hstar ↦ ?_⟩
    have hexp_nn : 0 ≤ 1 - 1 / d := sub_nonneg.mpr ((div_lt_one (zero_lt_one.trans hd)).mpr hd).le
    rw [cycleTourLength_eq_sum_cyclicSucc, sum_fin_eq_sum_sub_one_add (by omega : 1 ≤ n)]
    have hr : ∀ i : Fin (n - 1),
        0 ≤ dist (pts (σ ⟨i.1, by omega⟩)) (pts (σ (cyclicSucc ⟨i.1, by omega⟩))) ∧
          dist (pts (σ ⟨i.1, by omega⟩)) (pts (σ (cyclicSucc ⟨i.1, by omega⟩))) ≤ Δ :=
      fun _ ↦ ⟨dist_nonneg, Metric.dist_le_diam_of_mem hbd (mem_univ _) (mem_univ _)⟩
    have hsum_pre := sum_radii_le_of_isStarBallFamily hbd hd hreg (by omega : 1 ≤ n - 1) hstar hr
    have hsub_rpow : ((n - 1 : ℕ) : ℝ) ^ (1 - 1 / d) ≤ (n : ℝ) ^ (1 - 1 / d) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.sub_le n 1)) hexp_nn
    have hpre_le := hsum_pre.trans (mul_le_mul_of_nonneg_left hsub_rpow hC_star_pos.le)
    have hd_diam : dist (pts (σ ⟨n - 1, by omega⟩)) (pts (σ (cyclicSucc ⟨n - 1, by omega⟩))) ≤ Δ :=
      Metric.dist_le_diam_of_mem hbd (mem_univ _) (mem_univ _)
    have hrpow_ge_one : 1 ≤ (n : ℝ) ^ (1 - 1 / d) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) hexp_nn
    have hlast_le := hd_diam.trans ((by linarith : Δ ≤ Δ * 1).trans
      (mul_le_mul_of_nonneg_left hrpow_ge_one hΔ_pos.le))
    exact (add_le_add hpre_le hlast_le).trans_eq (by ring)
  · have : Subsingleton M := not_nontrivial_iff_subsingleton.mp hnt
    refine ⟨1, zero_lt_one, fun n _ pts σ _ ↦ ?_⟩
    rw [cycleTourLength_eq_zero_of_subsingleton pts σ, one_mul]
    exact Real.rpow_nonneg (Nat.cast_nonneg n) _

/-- Worst-case `O(n ^ (1 - 1 / d))` tour-length upper bound and tour existence for both the
Nearest-Neighbor and Greedy TSP heuristics on any metrically bounded Borel metric space carrying a
finite `IsDiamAhlforsRegular` measure of dimension `d > 1`. -/
theorem theorem2_heuristics_upper_bound {M : Type*} [MetricSpace M]
    [MeasurableSpace M] [BorelSpace M]
    (hbd : Bornology.IsBounded (Set.univ : Set M))
    {μ : Measure M} [IsFiniteMeasure μ] {d : ℝ} (hd : 1 < d)
    (hμ : IsDiamAhlforsRegular μ d) :
    ∃ C > 0, ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄, n₀ ≤ n → ∀ (pts : Fin n → M),
      (∀ σ : Equiv.Perm (Fin n), IsNearestNeighborTour pts σ →
        ProbabilityTheory.cycleTourLength pts σ ≤ C * (n : ℝ) ^ (1 - 1 / d)) ∧
      (∀ σ : Equiv.Perm (Fin n), IsGreedyTour pts σ →
        ProbabilityTheory.cycleTourLength pts σ ≤ C * (n : ℝ) ^ (1 - 1 / d)) ∧
      (∃ σ : Equiv.Perm (Fin n), IsNearestNeighborTour pts σ ∧
        ProbabilityTheory.cycleTourLength pts σ ≤ C * (n : ℝ) ^ (1 - 1 / d)) ∧
      (∃ σ : Equiv.Perm (Fin n), IsGreedyTour pts σ ∧
        ProbabilityTheory.cycleTourLength pts σ ≤ C * (n : ℝ) ^ (1 - 1 / d)) := by
  obtain ⟨C, hC_pos, hbound⟩ := exists_prefix_star_tour_bound hbd hd hμ
  refine ⟨C, hC_pos, 3, fun n hn pts ↦ ?_⟩
  have hnn_all : ∀ σ : Equiv.Perm (Fin n), IsNearestNeighborTour pts σ →
      ProbabilityTheory.cycleTourLength pts σ ≤ C * (n : ℝ) ^ (1 - 1 / d) :=
    fun σ hnn ↦ hbound hn pts σ hnn.isStarBallFamily
  have hgr_all : ∀ σ : Equiv.Perm (Fin n), IsGreedyTour pts σ →
      ProbabilityTheory.cycleTourLength pts σ ≤ C * (n : ℝ) ^ (1 - 1 / d) := by
    intro σ hgr
    have hinj : Function.Injective (fun i : Fin (n - 1) ↦ (⟨i.1, by omega⟩ : Fin n)) :=
      fun _ _ h ↦ Fin.ext (congrArg (Fin.val (n := n)) h)
    exact hbound hn pts σ ((hgr.isStarBallFamily hn).comp_injective hinj)
  obtain ⟨σ_nn, hσ_nn⟩ := exists_isNearestNeighborTour pts
  obtain ⟨σ_gr, hσ_gr⟩ := exists_isGreedyTour hn pts
  exact ⟨hnn_all, hgr_all, ⟨σ_nn, hσ_nn, hnn_all σ_nn hσ_nn⟩,
    ⟨σ_gr, hσ_gr, hgr_all σ_gr hσ_gr⟩⟩

/-- Worst-case `O(n ^ (1 - 1 / d))` tour-length upper bound and tour existence for both the
Nearest-Neighbor and Greedy TSP heuristics on any metrically bounded Borel metric space carrying a
canonical `MeasureTheory.IsAhlforsRegular d μ` measure with `1 < d`. -/
theorem theorem2_heuristics_upper_bound_ahlfors {M : Type*} [MetricSpace M]
    [MeasurableSpace M] [BorelSpace M]
    (hbd : Bornology.IsBounded (Set.univ : Set M))
    {μ : Measure M} {d : ℝ} (hd : 1 < d)
    [MeasureTheory.IsAhlforsRegular d μ] :
    ∃ C > 0, ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄, n₀ ≤ n → ∀ (pts : Fin n → M),
      (∀ σ : Equiv.Perm (Fin n), IsNearestNeighborTour pts σ →
        ProbabilityTheory.cycleTourLength pts σ ≤ C * (n : ℝ) ^ (1 - 1 / d)) ∧
      (∀ σ : Equiv.Perm (Fin n), IsGreedyTour pts σ →
        ProbabilityTheory.cycleTourLength pts σ ≤ C * (n : ℝ) ^ (1 - 1 / d)) ∧
      (∃ σ : Equiv.Perm (Fin n), IsNearestNeighborTour pts σ ∧
        ProbabilityTheory.cycleTourLength pts σ ≤ C * (n : ℝ) ^ (1 - 1 / d)) ∧
      (∃ σ : Equiv.Perm (Fin n), IsGreedyTour pts σ ∧
        ProbabilityTheory.cycleTourLength pts σ ≤ C * (n : ℝ) ^ (1 - 1 / d)) := by
  have : IsFiniteMeasure μ :=
    ⟨MeasureTheory.IsUpperAhlforsRegular.measure_lt_top_of_isBounded d hbd⟩
  exact theorem2_heuristics_upper_bound hbd hd (isDiamAhlforsRegular_of_measureTheory (μ := μ))

end MainTheorem

end Papers.arxiv_2310_03222

end
