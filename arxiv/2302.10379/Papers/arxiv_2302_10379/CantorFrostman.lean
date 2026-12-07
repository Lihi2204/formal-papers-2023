module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain, Junjie Shi, "An
   exponentially shrinking problem", arXiv:2302.10379, https://arxiv.org/abs/2302.10379v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Papers.arxiv_2302_10379.Defs

import PaperLib.MeasureTheory.Geometric.PointwiseFrostman
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProductMeasure

/-!
# Mass Distribution Principle and Tail Cantor–Frostman Lower Bounds

This module formalizes the probability-measure Mass Distribution Principle, rapid denominator
growth propagation, and the $d$-dimensional and one-dimensional tail Cantor–Frostman Hausdorff
dimension lower bounds for *An exponentially shrinking problem* by Mumtaz Hussain and Junjie Shi
(`arXiv:2302.10379v2`).

Given a denominator sequence $(q_j)_{j \ge 1}$ with logarithmic growth exponent
$h = \mathrm{logGrowthLiminf}(q) > \tau + 1$ and rapid tail growth
$4 q_j^{\tau + 1} \le q_{j+1}$ from stage $N \ge 1$ onward, we construct inside any open box
$\prod_{i=1}^d (a_i, b_i)$ of scaled side length $(b_i - a_i) q_N \ge 8$ a compact
coordinate-product Cantor subset $F$ along which $\|q_j x_i - \theta_i\| < q_j^{-\tau}$ holds for
every $j \ge N$ and $1 \le i \le d$. Pushing forward the infinite product of uniform level measures
from the symbolic tree onto $F$ and bounding small-ball intersections via shifted-rational counting
yields $\dim_H(S) \ge \frac{d (1 - \tau \, \mathrm{cumLogRatioLimsup}(q))}{\tau + 1}$ for every
superset $S \supseteq F$.

## Main declarations

- `Papers.arxiv_2302_10379.ofReal_le_dimH_of_isProbabilityMeasure_ball_le`,
  `Papers.arxiv_2302_10379.ofReal_le_dimH_of_isProbabilityMeasure_ball_le_of_le`:
  probability-measure Mass Distribution Principle on Borel metric spaces without redundant
  measurability assumptions on the support set.
- `Papers.arxiv_2302_10379.two_le_and_two_lt_rpow_of_tail_step`,
  `Papers.arxiv_2302_10379.one_le_of_growth_step`: propagation of $2 \le q_j$, $2 < q_j^\tau$,
  and strict monotonicity $q_j < q_{j+1}$ from rapid step growth
  $4 q_j^{\tau + 1} \le q_{j+1}$.
- `Papers.arxiv_2302_10379.le_dimH_of_tail_box_subset`: $d$-dimensional coordinate-product tail
  Cantor–Frostman Hausdorff dimension lower bound in `EuclideanSpace ℝ (Fin d)`.
- `Papers.arxiv_2302_10379.le_dimH_real_of_tail_Ioo_subset`: one-dimensional specialization on
  $\mathbb{R}$.

## Source correspondence

- `main.tex` (, lines 686--690):
  `Papers.arxiv_2302_10379.ofReal_le_dimH_of_isProbabilityMeasure_ball_le`,
  `Papers.arxiv_2302_10379.ofReal_le_dimH_of_isProbabilityMeasure_ball_le_of_le`.
- `main.tex` (Section 2.2, lines 691--767):
  `Papers.arxiv_2302_10379.two_le_and_two_lt_rpow_of_tail_step`,
  `Papers.arxiv_2302_10379.one_le_of_growth_step`,
  `Papers.arxiv_2302_10379.le_dimH_of_tail_box_subset`,
  `Papers.arxiv_2302_10379.le_dimH_real_of_tail_Ioo_subset`.

## Formalization Notes

In , measurability of $F$ is unnecessary once $\mu(F^c) = 0$ on a Borel metric space,
and both the positive-radius bound ($0 < r \le r_0$) and the literal $r \le r_0$ bound are provided.
In Section 2.2 (lines 733, 736, 766), the paper omits the factor $\tau$ before $\alpha$ in
$1 - \tau \alpha$ and uses $\liminf$ in place of $\limsup$
(`Papers.arxiv_2302_10379.cumLogRatioLimsup`) when taking the lower limit of
$-\sum_{i < k} \log q_i / \log q_k$; moreover, the Cantor tree is built on a rapid-growth tail
$j \ge N$ inside an open box of scaled width $(b_i - a_i) q_N \ge 8$ so that initial stages
$1 \le j < N$ can be handled separately in homogeneous and inhomogeneous regimes.
-/

@[expose] public section

open scoped ENNReal Topology

namespace Papers.arxiv_2302_10379

/-! ### Mass Distribution Principle for probability measures -/

/-- Mass Distribution Principle for a probability measure on a Borel metric space: if
$\mu(F^c) = 0$ and $\mu(B(x, r)) \le c r^s$ holds for all $x \in F$ and $0 < r \le r_0$
(with $c > 0$ and $r_0 > 0$), then $\dim_H(F) \ge s$. -/
theorem ofReal_le_dimH_of_isProbabilityMeasure_ball_le
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : MeasureTheory.Measure X} [MeasureTheory.IsProbabilityMeasure μ]
    {F : Set X} (hsupp : μ Fᶜ = 0) {c r₀ s : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀)
    (hball : ∀ x ∈ F, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      μ (Metric.ball x r) ≤ ENNReal.ofReal (c * r ^ s)) :
    ENNReal.ofReal s ≤ dimH F := by
  have hμF : μ F ≠ 0 := fun hF0 ↦ not_le_of_gt zero_lt_one <| calc
    (1 : ℝ≥0∞) = μ Set.univ := MeasureTheory.measure_univ.symm
    _ = μ (F ∪ Fᶜ) := by rw [Set.union_compl_self]
    _ ≤ μ F + μ Fᶜ := MeasureTheory.measure_union_le F Fᶜ
    _ = 0 := by simp [hF0, hsupp]
  refine MeasureTheory.ofReal_le_dimH_of_eventually_measure_ball_le_mul hμF fun x hx ↦ ⟨c, hc, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r ⟨hr_pos, hr_lt⟩
  exact hball x hx r hr_pos hr_lt.le

/-- Companion to `Papers.arxiv_2302_10379.ofReal_le_dimH_of_isProbabilityMeasure_ball_le` assuming
the ball measure bound for all $r \le r_0$. -/
theorem ofReal_le_dimH_of_isProbabilityMeasure_ball_le_of_le
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : MeasureTheory.Measure X} [MeasureTheory.IsProbabilityMeasure μ]
    {F : Set X} (hsupp : μ Fᶜ = 0) {c r₀ s : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀)
    (hball : ∀ x ∈ F, ∀ r : ℝ, r ≤ r₀ →
      μ (Metric.ball x r) ≤ ENNReal.ofReal (c * r ^ s)) :
    ENNReal.ofReal s ≤ dimH F :=
  ofReal_le_dimH_of_isProbabilityMeasure_ball_le hsupp hc hr₀
    fun x hx r _ hr_le ↦ hball x hx r hr_le

/-! ### Rapid-step denominator propagation -/

private lemma two_le_of_two_lt_rpow {m : ℕ} {τ : ℝ} (hτ : 0 < τ) (hm : 2 < (m : ℝ) ^ τ) :
    2 ≤ m := by
  rcases m with _ | _ | m
  · rw [Nat.cast_zero, Real.zero_rpow hτ.ne'] at hm; linarith
  · rw [Nat.cast_one, Real.one_rpow] at hm; linarith
  · omega

private lemma lt_succ_of_two_lt_rpow_of_step {a b : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (haτ : 2 < (a : ℝ) ^ τ) (hstep : 4 * (a : ℝ) ^ (τ + 1) ≤ (b : ℝ)) :
    a < b ∧ 2 < (b : ℝ) ^ τ := by
  have ha2 : 2 ≤ a := two_le_of_two_lt_rpow hτ haτ
  have ha_pos : (0 : ℝ) < a := by positivity
  have habR : (a : ℝ) < (b : ℝ) := by rw [Real.rpow_add_one ha_pos.ne' τ] at hstep; nlinarith
  exact ⟨Nat.cast_lt.mp habR, haτ.trans_le (Real.rpow_le_rpow ha_pos.le habR.le hτ.le)⟩

/-- If $\tau > 0$, $q_N^\tau > 2$, and $4 q_j^{\tau + 1} \le q_{j+1}$ for every $j \ge N$, then
every tail index $j \ge N$ satisfies $2 \le q_j$, $2 < q_j^\tau$, and $q_j < q_{j+1}$. -/
theorem two_le_and_two_lt_rpow_of_tail_step
    {q : ℕ → ℕ} {τ : ℝ} {N : ℕ} (hτ : 0 < τ) (hqNτ : 2 < (q N : ℝ) ^ τ)
    (hstep : ∀ j : ℕ, N ≤ j → 4 * (q j : ℝ) ^ (τ + 1) ≤ (q (j + 1) : ℝ))
    {j : ℕ} (hj : N ≤ j) :
    2 ≤ q j ∧ 2 < (q j : ℝ) ^ τ ∧ q j < q (j + 1) := by
  induction j, hj using Nat.le_induction with
  | base =>
    exact ⟨two_le_of_two_lt_rpow hτ hqNτ, hqNτ,
      (lt_succ_of_two_lt_rpow_of_step hτ hqNτ (hstep N le_rfl)).1⟩
  | succ k hk ih =>
    have hk_next := lt_succ_of_two_lt_rpow_of_step hτ ih.2.1 (hstep k hk)
    have hk1_next :=
      lt_succ_of_two_lt_rpow_of_step hτ hk_next.2 (hstep (k + 1) (Nat.le_succ_of_le hk))
    exact ⟨two_le_of_two_lt_rpow hτ hk_next.2, hk_next.2, hk1_next.1⟩

/-- If $\tau > 0$, $q_1^\tau > 2$, and $4 q_j^{\tau + 1} \le q_{j+1}$ for all $j \ge 1$, then
$1 \le q_j$ holds for every $j \ge 1$. -/
theorem one_le_of_growth_step
    {q : ℕ → ℕ} {τ : ℝ} (hτ : 0 < τ) (hq1τ : 2 < (q 1 : ℝ) ^ τ)
    (hstep : ∀ j : ℕ, 1 ≤ j → 4 * (q j : ℝ) ^ (τ + 1) ≤ (q (j + 1) : ℝ)) :
    ∀ j : ℕ, 1 ≤ j → 1 ≤ q j := fun j hj ↦
  Nat.le_trans (by omega) (two_le_and_two_lt_rpow_of_tail_step hτ hq1τ hstep hj).1

/-! ### One-dimensional tail Cantor tree -/

private def IsRapidSeq (Q : ℕ → ℕ) (τ : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ Q n ∧ 2 < (Q n : ℝ) ^ τ ∧ 4 * (Q n : ℝ) ^ (τ + 1) ≤ (Q (n + 1) : ℝ)

private noncomputable def halfWidth (Q : ℕ → ℕ) (τ : ℝ) (n : ℕ) : ℝ :=
  (7 / 8 : ℝ) * (Q n : ℝ) ^ (-(τ + 1))

private noncomputable def branchCount (Q : ℕ → ℕ) (τ : ℝ) : ℕ → ℕ
  | 0 => 2
  | n + 1 => ⌈(Q (n + 1) : ℝ) / (2 * (Q n : ℝ) ^ (τ + 1))⌉₊

private noncomputable def selectInt {T : Set ℤ} (hfin : T.Finite) {m : ℕ}
    (hm : m ≤ T.ncard) : Fin m → ℤ :=
  let s : Finset ℤ := hfin.toFinset
  have hs : m ≤ s.card := by rwa [← Set.ncard_eq_toFinset_card T hfin]
  fun b ↦ s.orderEmbOfFin rfl (Fin.castLE hs b)

private lemma selectInt_mem {T : Set ℤ} (hfin : T.Finite) {m : ℕ} (hm : m ≤ T.ncard)
    (b : Fin m) : selectInt hfin hm b ∈ T :=
  hfin.mem_toFinset.mp (Finset.orderEmbOfFin_mem hfin.toFinset rfl _)

private lemma selectInt_injective {T : Set ℤ} (hfin : T.Finite) {m : ℕ} (hm : m ≤ T.ncard) :
    Function.Injective (selectInt hfin hm) :=
  (hfin.toFinset.orderEmbOfFin rfl).injective.comp (Fin.castLE_injective _)

private lemma tendsto_natCast_atTop_of_lt_succ {Q : ℕ → ℕ} (hQ_mono : ∀ n : ℕ, Q n < Q (n + 1)) :
    Filter.Tendsto (fun n : ℕ ↦ (Q n : ℝ)) Filter.atTop Filter.atTop := by
  have hn_le : ∀ n : ℕ, n ≤ Q n := fun n ↦ by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hQ_mono n))
  exact Filter.tendsto_atTop_mono (fun n ↦ Nat.cast_le.mpr (hn_le n)) tendsto_natCast_atTop_atTop

section OneDimCantor

variable {Q : ℕ → ℕ} {τ a₀ b₀ : ℝ}

private lemma q_pos_of_rapid (hQ : IsRapidSeq Q τ) (n : ℕ) : (0 : ℝ) < Q n :=
  Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_two (hQ n).1)

private lemma halfWidth_pos (hQ : IsRapidSeq Q τ) (n : ℕ) : 0 < halfWidth Q τ n :=
  mul_pos (by norm_num) (Real.rpow_pos_of_pos (q_pos_of_rapid hQ n) _)

private lemma halfWidth_mul_lt (hQ : IsRapidSeq Q τ) (n : ℕ) :
    halfWidth Q τ n * (Q n : ℝ) < 7 / 16 := by
  have hQn_pos := q_pos_of_rapid hQ n
  have hτ_pos : 0 < (Q n : ℝ) ^ τ := Real.rpow_pos_of_pos hQn_pos τ
  have hprod : halfWidth Q τ n * (Q n : ℝ) = (7 / 8 : ℝ) / (Q n : ℝ) ^ τ := by
    dsimp [halfWidth]; rw [Real.rpow_neg hQn_pos.le, Real.rpow_add_one hQn_pos.ne' τ]
    field_simp [hQn_pos.ne', hτ_pos.ne']
  rw [hprod, div_lt_iff₀ hτ_pos]; linarith [(hQ n).2.1]

private lemma two_le_branchCount (hQ : IsRapidSeq Q τ) (n : ℕ) : 2 ≤ branchCount Q τ n := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    dsimp [branchCount]
    have hden_pos : 0 < 2 * (Q n : ℝ) ^ (τ + 1) :=
      mul_pos two_pos (Real.rpow_pos_of_pos (q_pos_of_rapid hQ n) (τ + 1))
    have hrat_ge : (2 : ℝ) ≤ (Q (n + 1) : ℝ) / (2 * (Q n : ℝ) ^ (τ + 1)) := by
      rw [le_div_iff₀ hden_pos]; linarith [(hQ n).2.2]
    exact Nat.cast_le.mp (hrat_ge.trans (Nat.le_ceil _))

private lemma div_le_branchCount_succ (Q : ℕ → ℕ) (τ : ℝ) (n : ℕ) :
    (Q (n + 1) : ℝ) / (2 * (Q n : ℝ) ^ (τ + 1)) ≤ (branchCount Q τ (n + 1) : ℝ) :=
  Nat.le_ceil _

private lemma tendsto_halfWidth_zero (hτ : 0 < τ) (hQ_mono : ∀ n : ℕ, Q n < Q (n + 1)) :
    Filter.Tendsto (halfWidth Q τ) Filter.atTop (nhds 0) := by
  have hrpow : Filter.Tendsto (fun n : ℕ ↦ (Q n : ℝ) ^ (-(τ + 1))) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < τ + 1)).comp
      (tendsto_natCast_atTop_of_lt_succ hQ_mono)
  unfold halfWidth; simpa only [mul_zero] using hrpow.const_mul (7 / 8 : ℝ)

private lemma two_le_ncard_init_shiftedRatSet (ϑ : ℝ) (hQ : IsRapidSeq Q τ)
    (hab₀ : 8 ≤ (b₀ - a₀) * (Q 0 : ℝ)) :
    branchCount Q τ 0 ≤
      (shiftedRatSet ϑ (Q 0) (a₀ + halfWidth Q τ 0) (b₀ - halfWidth Q τ 0)).ncard := by
  have hQ0_pos := q_pos_of_rapid hQ 0
  have hρ0 := halfWidth_mul_lt hQ 0
  have hwidth : 57 / 8 < ((b₀ - halfWidth Q τ 0) - (a₀ + halfWidth Q τ 0)) * (Q 0 : ℝ) := by
    have heq : ((b₀ - halfWidth Q τ 0) - (a₀ + halfWidth Q τ 0)) * (Q 0 : ℝ) =
        (b₀ - a₀) * (Q 0 : ℝ) - 2 * (halfWidth Q τ 0 * (Q 0 : ℝ)) := by ring
    linarith
  have hab_le : a₀ + halfWidth Q τ 0 ≤ b₀ - halfWidth Q τ 0 := by
    have hpos : 0 < ((b₀ - halfWidth Q τ 0) - (a₀ + halfWidth Q τ 0)) * (Q 0 : ℝ) := by linarith
    linarith [pos_of_mul_pos_left hpos hQ0_pos.le]
  have hncard := sub_two_le_ncard_shiftedRatSet (Nat.le_trans one_le_two (hQ 0).1) ϑ hab_le
  exact Nat.cast_le.mp (by linarith : (2 : ℝ) ≤ _)

private lemma branchCount_succ_le_ncard_step_shiftedRatSet (ϑ : ℝ) (hQ : IsRapidSeq Q τ)
    (n : ℕ) (c : ℝ) :
    branchCount Q τ (n + 1) ≤
      (shiftedRatSet ϑ (Q (n + 1))
        (c - halfWidth Q τ n + halfWidth Q τ (n + 1))
        (c + halfWidth Q τ n - halfWidth Q τ (n + 1))).ncard := by
  have hQ1_pos := q_pos_of_rapid hQ (n + 1)
  have hQ0_pos := q_pos_of_rapid hQ n
  let R : ℝ := (Q (n + 1) : ℝ) / (2 * (Q n : ℝ) ^ (τ + 1))
  have hden_pos : 0 < 2 * (Q n : ℝ) ^ (τ + 1) :=
    mul_pos two_pos (Real.rpow_pos_of_pos hQ0_pos (τ + 1))
  have hR2 : 2 ≤ R := by dsimp [R]; rw [le_div_iff₀ hden_pos]; linarith [(hQ n).2.2]
  have h2ρ : 2 * halfWidth Q τ n * (Q (n + 1) : ℝ) = (7 / 2 : ℝ) * R := by
    dsimp [halfWidth, R]; rw [Real.rpow_neg hQ0_pos.le]
    field_simp [(Real.rpow_pos_of_pos hQ0_pos (τ + 1)).ne']; ring
  have hρ_next := halfWidth_mul_lt hQ (n + 1)
  let lo : ℝ := c - halfWidth Q τ n + halfWidth Q τ (n + 1)
  let hi : ℝ := c + halfWidth Q τ n - halfWidth Q τ (n + 1)
  have hwidth : (7 / 2 : ℝ) * R - 7 / 8 < (hi - lo) * (Q (n + 1) : ℝ) := by
    have heq : (hi - lo) * (Q (n + 1) : ℝ) = 2 * halfWidth Q τ n * (Q (n + 1) : ℝ) -
        2 * (halfWidth Q τ (n + 1) * (Q (n + 1) : ℝ)) := by dsimp [lo, hi]; ring
    linarith
  have hlo_hi : lo ≤ hi := by
    have hpos : 0 < (hi - lo) * (Q (n + 1) : ℝ) := by linarith
    linarith [pos_of_mul_pos_left hpos hQ1_pos.le]
  have hncard := sub_two_le_ncard_shiftedRatSet (Nat.le_trans one_le_two (hQ (n + 1)).1) ϑ hlo_hi
  have hceil_lt : (branchCount Q τ (n + 1) : ℝ) < R + 1 := Nat.ceil_lt_add_one (by linarith)
  exact (Nat.cast_lt.mp (by linarith : (branchCount Q τ (n + 1) : ℝ) < _)).le

private noncomputable def stepNum (ϑ : ℝ) (hQ : IsRapidSeq Q τ) (n : ℕ) (c : ℝ) :
    Fin (branchCount Q τ (n + 1)) → ℤ :=
  selectInt (finite_shiftedRatSet (Nat.le_trans one_le_two (hQ (n + 1)).1) ϑ
    (c - halfWidth Q τ n + halfWidth Q τ (n + 1))
    (c + halfWidth Q τ n - halfWidth Q τ (n + 1)))
    (branchCount_succ_le_ncard_step_shiftedRatSet ϑ hQ n c)

private noncomputable def pSeq (ϑ : ℝ) (hQ : IsRapidSeq Q τ)
    (hab₀ : 8 ≤ (b₀ - a₀) * (Q 0 : ℝ)) (α : ∀ n : ℕ, Fin (branchCount Q τ n)) : ℕ → ℤ
  | 0 => selectInt (finite_shiftedRatSet (Nat.le_trans one_le_two (hQ 0).1) ϑ
      (a₀ + halfWidth Q τ 0) (b₀ - halfWidth Q τ 0))
      (two_le_ncard_init_shiftedRatSet ϑ hQ hab₀) (α 0)
  | n + 1 => stepNum ϑ hQ n (((pSeq ϑ hQ hab₀ α n : ℝ) + ϑ) / (Q n : ℝ)) (α (n + 1))

private noncomputable def cSeq (ϑ : ℝ) (hQ : IsRapidSeq Q τ)
    (hab₀ : 8 ≤ (b₀ - a₀) * (Q 0 : ℝ)) (α : ∀ n : ℕ, Fin (branchCount Q τ n)) (n : ℕ) : ℝ :=
  ((pSeq ϑ hQ hab₀ α n : ℝ) + ϑ) / (Q n : ℝ)

private noncomputable def branchNum (ϑ : ℝ) (hQ : IsRapidSeq Q τ)
    (hab₀ : 8 ≤ (b₀ - a₀) * (Q 0 : ℝ)) (α : ∀ n : ℕ, Fin (branchCount Q τ n)) :
    (n : ℕ) → Fin (branchCount Q τ n) → ℤ
  | 0 => selectInt (finite_shiftedRatSet (Nat.le_trans one_le_two (hQ 0).1) ϑ
      (a₀ + halfWidth Q τ 0) (b₀ - halfWidth Q τ 0)) (two_le_ncard_init_shiftedRatSet ϑ hQ hab₀)
  | n + 1 => stepNum ϑ hQ n (cSeq ϑ hQ hab₀ α n)

private lemma pSeq_eq_branchNum (ϑ : ℝ) (hQ : IsRapidSeq Q τ) (hab₀ : 8 ≤ (b₀ - a₀) * (Q 0 : ℝ))
    (α : ∀ n : ℕ, Fin (branchCount Q τ n)) (n : ℕ) :
    pSeq ϑ hQ hab₀ α n = branchNum ϑ hQ hab₀ α n (α n) := by cases n <;> rfl

private lemma branchNum_injective (ϑ : ℝ) (hQ : IsRapidSeq Q τ) (hab₀ : 8 ≤ (b₀ - a₀) * (Q 0 : ℝ))
    (α : ∀ n : ℕ, Fin (branchCount Q τ n)) (n : ℕ) :
    Function.Injective (branchNum ϑ hQ hab₀ α n) := by
  cases n <;> (dsimp [branchNum, stepNum]; exact selectInt_injective _ _)

private lemma cSeq_congr (ϑ : ℝ) (hQ : IsRapidSeq Q τ) (hab₀ : 8 ≤ (b₀ - a₀) * (Q 0 : ℝ))
    {α β : ∀ n : ℕ, Fin (branchCount Q τ n)} {n : ℕ} (h : ∀ k ≤ n, α k = β k) :
    cSeq ϑ hQ hab₀ α n = cSeq ϑ hQ hab₀ β n := by
  have hp : pSeq ϑ hQ hab₀ α n = pSeq ϑ hQ hab₀ β n := by
    induction n with
    | zero => dsimp [pSeq]; rw [h 0 le_rfl]
    | succ n ih => dsimp [pSeq]; rw [ih fun k hk ↦ h k (Nat.le_succ_of_le hk), h (n + 1) le_rfl]
  dsimp [cSeq]; rw [hp]

private lemma branchNum_congr (ϑ : ℝ) (hQ : IsRapidSeq Q τ) (hab₀ : 8 ≤ (b₀ - a₀) * (Q 0 : ℝ))
    {α β : ∀ n : ℕ, Fin (branchCount Q τ n)} {n : ℕ} (h : ∀ k < n, α k = β k) :
    branchNum ϑ hQ hab₀ α n = branchNum ϑ hQ hab₀ β n := by
  cases n with
  | zero => rfl
  | succ n => dsimp [branchNum]; rw [cSeq_congr ϑ hQ hab₀ fun k hk ↦ h k (Nat.lt_succ_of_le hk)]

private noncomputable def coordLim (ϑ : ℝ) (hQ : IsRapidSeq Q τ)
    (hab₀ : 8 ≤ (b₀ - a₀) * (Q 0 : ℝ)) (α : ∀ n : ℕ, Fin (branchCount Q τ n)) : ℝ :=
  ⨆ n : ℕ, (cSeq ϑ hQ hab₀ α n - halfWidth Q τ n)

private lemma coordLim_mem_Icc (ϑ : ℝ) (hQ : IsRapidSeq Q τ) (hab₀ : 8 ≤ (b₀ - a₀) * (Q 0 : ℝ))
    (α : ∀ n : ℕ, Fin (branchCount Q τ n)) (n : ℕ) :
    cSeq ϑ hQ hab₀ α n - halfWidth Q τ n ≤ coordLim ϑ hQ hab₀ α ∧
      coordLim ϑ hQ hab₀ α ≤ cSeq ϑ hQ hab₀ α n + halfWidth Q τ n := by
  let L : ℕ → ℝ := fun k ↦ cSeq ϑ hQ hab₀ α k - halfWidth Q τ k
  let R : ℕ → ℝ := fun k ↦ cSeq ϑ hQ hab₀ α k + halfWidth Q τ k
  have hLR_self : ∀ k : ℕ, L k ≤ R k := fun k ↦ by dsimp [L, R]; linarith [halfWidth_pos hQ k]
  have hnest : ∀ k : ℕ, L k ≤ L (k + 1) ∧ R (k + 1) ≤ R k := fun k ↦ by
    have hmem : pSeq ϑ hQ hab₀ α (k + 1) ∈ shiftedRatSet ϑ (Q (k + 1))
        (cSeq ϑ hQ hab₀ α k - halfWidth Q τ k + halfWidth Q τ (k + 1))
        (cSeq ϑ hQ hab₀ α k + halfWidth Q τ k - halfWidth Q τ (k + 1)) := by
      dsimp [pSeq, stepNum]; exact selectInt_mem _ _ (α (k + 1))
    rw [mem_shiftedRatSet, Set.mem_Ioo] at hmem
    change cSeq ϑ hQ hab₀ α k - halfWidth Q τ k + halfWidth Q τ (k + 1) < cSeq ϑ hQ hab₀ α (k + 1) ∧
      cSeq ϑ hQ hab₀ α (k + 1) < cSeq ϑ hQ hab₀ α k + halfWidth Q τ k - halfWidth Q τ (k + 1)
      at hmem
    exact ⟨by dsimp [L]; linarith [hmem.1], by dsimp [R]; linarith [hmem.2]⟩
  have hL_mono : Monotone L := monotone_nat_of_le_succ fun k ↦ (hnest k).1
  have hR_anti : Antitone R := antitone_nat_of_succ_le fun k ↦ (hnest k).2
  have hLR_all : ∀ u v : ℕ, L u ≤ R v := fun u v ↦
    (hL_mono (le_max_left u v)).trans ((hLR_self (max u v)).trans (hR_anti (le_max_right u v)))
  have hbdd : BddAbove (Set.range L) := ⟨R 0, by rintro _ ⟨u, rfl⟩; exact hLR_all u 0⟩
  exact ⟨le_ciSup hbdd n, ciSup_le fun u ↦ hLR_all u n⟩

private lemma coordLim_mem_Ioo (ϑ : ℝ) (hQ : IsRapidSeq Q τ) (hab₀ : 8 ≤ (b₀ - a₀) * (Q 0 : ℝ))
    (α : ∀ n : ℕ, Fin (branchCount Q τ n)) :
    coordLim ϑ hQ hab₀ α ∈ Set.Ioo a₀ b₀ := by
  have h0 := coordLim_mem_Icc ϑ hQ hab₀ α 0
  have hmem : pSeq ϑ hQ hab₀ α 0 ∈
      shiftedRatSet ϑ (Q 0) (a₀ + halfWidth Q τ 0) (b₀ - halfWidth Q τ 0) := by
    dsimp [pSeq]; exact selectInt_mem _ _ (α 0)
  rw [mem_shiftedRatSet, Set.mem_Ioo] at hmem
  change a₀ + halfWidth Q τ 0 < cSeq ϑ hQ hab₀ α 0 ∧
    cSeq ϑ hQ hab₀ α 0 < b₀ - halfWidth Q τ 0 at hmem
  exact ⟨by linarith [hmem.1, h0.1], by linarith [hmem.2, h0.2]⟩

private lemma distInt_coordLim_lt (ϑ : ℝ) (hQ : IsRapidSeq Q τ) (hab₀ : 8 ≤ (b₀ - a₀) * (Q 0 : ℝ))
    (α : ∀ n : ℕ, Fin (branchCount Q τ n)) (n : ℕ) :
    Real.distInt ((Q n : ℝ) * coordLim ϑ hQ hab₀ α - ϑ) < (Q n : ℝ) ^ (-τ) := by
  have hQn_pos := q_pos_of_rapid hQ n
  have hIcc := coordLim_mem_Icc ϑ hQ hab₀ α n
  have habs : |coordLim ϑ hQ hab₀ α - cSeq ϑ hQ hab₀ α n| ≤ halfWidth Q τ n :=
    abs_le.mpr ⟨by linarith [hIcc.1], by linarith [hIcc.2]⟩
  have hmul : (Q n : ℝ) * coordLim ϑ hQ hab₀ α - ϑ - (pSeq ϑ hQ hab₀ α n : ℝ) =
      (Q n : ℝ) * (coordLim ϑ hQ hab₀ α - cSeq ϑ hQ hab₀ α n) := by
    dsimp [cSeq]; field_simp [hQn_pos.ne']; ring
  have hρ_eq : (Q n : ℝ) * halfWidth Q τ n = (7 / 8 : ℝ) * (Q n : ℝ) ^ (-τ) := by
    dsimp [halfWidth]
    rw [Real.rpow_neg hQn_pos.le, Real.rpow_add_one hQn_pos.ne' τ, Real.rpow_neg hQn_pos.le]
    field_simp [hQn_pos.ne', (Real.rpow_pos_of_pos hQn_pos τ).ne']
  calc Real.distInt ((Q n : ℝ) * coordLim ϑ hQ hab₀ α - ϑ)
      ≤ |(Q n : ℝ) * coordLim ϑ hQ hab₀ α - ϑ - (pSeq ϑ hQ hab₀ α n : ℝ)| :=
        Real.distInt_le_abs_sub_int _ (pSeq ϑ hQ hab₀ α n)
    _ = (Q n : ℝ) * |coordLim ϑ hQ hab₀ α - cSeq ϑ hQ hab₀ α n| := by
        rw [hmul, abs_mul, abs_of_pos hQn_pos]
    _ ≤ (Q n : ℝ) * halfWidth Q τ n := mul_le_mul_of_nonneg_left habs hQn_pos.le
    _ = (7 / 8 : ℝ) * (Q n : ℝ) ^ (-τ) := hρ_eq
    _ < (Q n : ℝ) ^ (-τ) := by linarith [Real.rpow_pos_of_pos hQn_pos (-τ)]

private lemma abs_coordLim_sub_le_of_eq_le (ϑ : ℝ) (hQ : IsRapidSeq Q τ)
    (hab₀ : 8 ≤ (b₀ - a₀) * (Q 0 : ℝ)) {α β : ∀ n : ℕ, Fin (branchCount Q τ n)} {n : ℕ}
    (h : ∀ k ≤ n, α k = β k) :
    |coordLim ϑ hQ hab₀ α - coordLim ϑ hQ hab₀ β| ≤ 2 * halfWidth Q τ n := by
  have hα := coordLim_mem_Icc ϑ hQ hab₀ α n
  have hβ := coordLim_mem_Icc ϑ hQ hab₀ β n
  rw [← cSeq_congr ϑ hQ hab₀ h] at hβ
  exact abs_le.mpr ⟨by linarith [hα.1, hβ.2], by linarith [hα.2, hβ.1]⟩

private lemma one_div_eight_mul_lt_abs_coordLim_sub (ϑ : ℝ) (hQ : IsRapidSeq Q τ)
    (hab₀ : 8 ≤ (b₀ - a₀) * (Q 0 : ℝ)) {α β : ∀ n : ℕ, Fin (branchCount Q τ n)} {n : ℕ}
    (hprev : ∀ k < n, α k = β k) (hne : α n ≠ β n) :
    1 / (8 * (Q n : ℝ)) < |coordLim ϑ hQ hab₀ α - coordLim ϑ hQ hab₀ β| := by
  have hQn_pos := q_pos_of_rapid hQ n
  have hp_ne : pSeq ϑ hQ hab₀ α n ≠ pSeq ϑ hQ hab₀ β n := by
    rw [pSeq_eq_branchNum, pSeq_eq_branchNum, ← branchNum_congr ϑ hQ hab₀ hprev]
    exact (branchNum_injective ϑ hQ hab₀ α n).ne hne
  have hp_diff : (1 : ℝ) ≤ |(pSeq ϑ hQ hab₀ α n : ℝ) - (pSeq ϑ hQ hab₀ β n : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hp_ne)
  have hc_diff : 1 / (Q n : ℝ) ≤ |cSeq ϑ hQ hab₀ α n - cSeq ϑ hQ hab₀ β n| := by
    rw [show cSeq ϑ hQ hab₀ α n - cSeq ϑ hQ hab₀ β n =
      ((pSeq ϑ hQ hab₀ α n : ℝ) - (pSeq ϑ hQ hab₀ β n : ℝ)) / (Q n : ℝ) by dsimp [cSeq]; ring,
      abs_div, abs_of_pos hQn_pos]
    exact div_le_div_of_nonneg_right hp_diff hQn_pos.le
  have hα := coordLim_mem_Icc ϑ hQ hab₀ α n
  have hβ := coordLim_mem_Icc ϑ hQ hab₀ β n
  have hα_abs : |cSeq ϑ hQ hab₀ α n - coordLim ϑ hQ hab₀ α| ≤ halfWidth Q τ n :=
    abs_le.mpr ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hβ_abs : |coordLim ϑ hQ hab₀ β - cSeq ϑ hQ hab₀ β n| ≤ halfWidth Q τ n :=
    abs_le.mpr ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
  have htri : |cSeq ϑ hQ hab₀ α n - cSeq ϑ hQ hab₀ β n| ≤
      |cSeq ϑ hQ hab₀ α n - coordLim ϑ hQ hab₀ α| +
        |coordLim ϑ hQ hab₀ α - coordLim ϑ hQ hab₀ β| +
        |coordLim ϑ hQ hab₀ β - cSeq ϑ hQ hab₀ β n| :=
    (abs_sub_le _ (coordLim ϑ hQ hab₀ β) _).trans (by gcongr; exact abs_sub_le _ _ _)
  have hgap : 1 / (8 * (Q n : ℝ)) < 1 / (Q n : ℝ) - 2 * halfWidth Q τ n := by
    rw [div_lt_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 8) hQn_pos)]
    have hmul : (1 / (Q n : ℝ) - 2 * halfWidth Q τ n) * (8 * (Q n : ℝ)) =
        8 - 16 * (halfWidth Q τ n * (Q n : ℝ)) := by field_simp [hQn_pos.ne']; ring
    linarith [halfWidth_mul_lt hQ n]
  linarith

private lemma exists_finset_branch_hit_card_le (ϑ : ℝ) (hQ : IsRapidSeq Q τ)
    (hab₀ : 8 ≤ (b₀ - a₀) * (Q 0 : ℝ)) (α : ∀ n : ℕ, Fin (branchCount Q τ n))
    (k : ℕ) (y : ℝ) {r : ℝ} (hr : 1 / (8 * (Q k : ℝ)) ≤ r) :
    ∃ A : Finset (Fin (branchCount Q τ k)),
      (A.card : ℝ) ≤ 26 * r * (Q k : ℝ) ∧
        ∀ β : ∀ n : ℕ, Fin (branchCount Q τ n),
          (∀ j < k, β j = α j) → |coordLim ϑ hQ hab₀ β - y| < r → β k ∈ A := by
  classical
  have hQk1 : 1 ≤ Q k := Nat.le_trans one_le_two (hQ k).1
  have hQk_pos := q_pos_of_rapid hQ k
  have hr_pos : 0 < r := lt_of_lt_of_le (one_div_pos.mpr (by positivity)) hr
  let T : Set ℤ := shiftedRatSet ϑ (Q k) (y - r - halfWidth Q τ k) (y + r + halfWidth Q τ k)
  let A : Finset (Fin (branchCount Q τ k)) :=
    Finset.univ.filter fun b ↦ branchNum ϑ hQ hab₀ α k b ∈ T
  refine ⟨A, ?_, fun β hprev hdist ↦ ?_⟩
  · have hT_fin : T.Finite := finite_shiftedRatSet hQk1 ϑ _ _
    have hcard_le : A.card ≤ T.ncard := by
      rw [Set.ncard_eq_toFinset_card T hT_fin,
        ← Finset.card_image_of_injective A (branchNum_injective ϑ hQ hab₀ α k)]
      refine Finset.card_le_card fun p hp ↦ ?_
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hp
      exact hT_fin.mem_toFinset.mpr (Finset.mem_filter.mp hb).2
    have hρ_pos := halfWidth_pos hQ k
    have hlo_hi : y - r - halfWidth Q τ k ≤ y + r + halfWidth Q τ k := by linarith
    have hncard_le := ncard_shiftedRatSet_le_add_two hQk1 ϑ hlo_hi
    have h1_le : 1 ≤ 8 * r * (Q k : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ 8 * (Q k : ℝ))
      rw [one_div_mul_cancel (by positivity : (8 * (Q k : ℝ)) ≠ 0)] at hmul; linarith
    have hw : ((y + r + halfWidth Q τ k) - (y - r - halfWidth Q τ k)) * (Q k : ℝ) =
        2 * r * (Q k : ℝ) + 2 * (halfWidth Q τ k * (Q k : ℝ)) := by ring
    have hcardR : (A.card : ℝ) ≤ (T.ncard : ℝ) := Nat.cast_le.mpr hcard_le
    dsimp [T] at hcardR
    linarith [halfWidth_mul_lt hQ k]
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [branchNum_congr ϑ hQ hab₀ (fun j hj ↦ (hprev j hj).symm), ← pSeq_eq_branchNum,
      mem_shiftedRatSet, Set.mem_Ioo]
    change y - r - halfWidth Q τ k < cSeq ϑ hQ hab₀ β k ∧
      cSeq ϑ hQ hab₀ β k < y + r + halfWidth Q τ k
    have hIcc := coordLim_mem_Icc ϑ hQ hab₀ β k
    exact ⟨by linarith [hIcc.2, (abs_lt.mp hdist).1], by linarith [hIcc.1, (abs_lt.mp hdist).2]⟩

end OneDimCantor

/-! ### Product symbolic probability measure -/

private abbrev SymSpace (d : ℕ) (m : ℕ → ℕ) : Type :=
  ∀ n : ℕ, Fin d → Fin (m n)

private noncomputable def levelMeasure (d : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    MeasureTheory.Measure (Fin d → Fin m) :=
  (PMF.ofFintype (fun _ : Fin d → Fin m ↦ (((m ^ d : ℕ) : ℝ≥0∞)⁻¹)) (by
    have hne : (m ^ d : ℕ) ≠ 0 := pow_ne_zero d (by omega)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
      Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hne) (ENNReal.natCast_ne_top _))).toMeasure

private instance instIsProbabilityMeasureLevelMeasure (d : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    MeasureTheory.IsProbabilityMeasure (levelMeasure d hm) := by
  dsimp [levelMeasure]; infer_instance

private lemma levelMeasure_coe_finset (d : ℕ) {m : ℕ} (hm : 2 ≤ m) (S : Finset (Fin d → Fin m)) :
    levelMeasure d hm (S : Set (Fin d → Fin m)) =
      ENNReal.ofReal ((S.card : ℝ) * ((m : ℝ)⁻¹) ^ d) := by
  have hm_pos : (0 : ℝ) < m := by positivity
  rw [levelMeasure, PMF.toMeasure_ofFintype_apply _ (S : Set (Fin d → Fin m)) S.measurableSet,
    tsum_fintype, Finset.sum_indicator_subset _ S.subset_univ]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  congr 1
  rw [ENNReal.ofReal_pow (inv_nonneg.mpr hm_pos.le), ENNReal.ofReal_inv_of_pos hm_pos,
    ENNReal.ofReal_natCast, Nat.cast_pow, ENNReal.inv_pow]

private noncomputable def treeMeasure (d : ℕ) {m : ℕ → ℕ} (hm : ∀ n : ℕ, 2 ≤ m n) :
    MeasureTheory.Measure (SymSpace d m) :=
  MeasureTheory.Measure.infinitePi fun n ↦ levelMeasure d (hm n)

private instance instIsProbabilityMeasureTreeMeasure (d : ℕ) {m : ℕ → ℕ}
    (hm : ∀ n : ℕ, 2 ≤ m n) : MeasureTheory.IsProbabilityMeasure (treeMeasure d hm) := by
  dsimp [treeMeasure]; infer_instance

private lemma prod_levelMeasure_singleton (d : ℕ) {m : ℕ → ℕ} (hm : ∀ n : ℕ, 2 ≤ m n)
    (k : ℕ) (ω : SymSpace d m) :
    (∏ j ∈ Finset.range k, levelMeasure d (hm j) {ω j}) =
      ENNReal.ofReal ((∏ j ∈ Finset.range k, (m j : ℝ)⁻¹) ^ d) := by
  rw [← Finset.prod_pow,
    ENNReal.ofReal_prod_of_nonneg fun j _ ↦ pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) d]
  exact Finset.prod_congr rfl fun j _ ↦ by simpa using levelMeasure_coe_finset d (hm j) {ω j}

private lemma treeMeasure_cyl_le (d : ℕ) {m : ℕ → ℕ} (hm : ∀ n : ℕ, 2 ≤ m n)
    (k : ℕ) (ω : SymSpace d m) :
    treeMeasure d hm {ω' : SymSpace d m | ∀ j < k, ω' j = ω j} =
      ENNReal.ofReal ((∏ j ∈ Finset.range k, (m j : ℝ)⁻¹) ^ d) := by
  have hset : {ω' : SymSpace d m | ∀ j < k, ω' j = ω j} =
      (Finset.range k : Set ℕ).pi (fun j ↦ ({ω j} : Set (Fin d → Fin (m j)))) := by ext ω'; simp
  rw [hset, treeMeasure,
    MeasureTheory.Measure.infinitePi_pi _ (fun j _ ↦ MeasurableSet.singleton (ω j)),
    prod_levelMeasure_singleton]

private lemma treeMeasure_cyl_and_finset_le (d : ℕ) {m : ℕ → ℕ} (hm : ∀ n : ℕ, 2 ≤ m n)
    (k : ℕ) (ω : SymSpace d m) (A : Fin d → Finset (Fin (m k))) :
    treeMeasure d hm
      {ω' : SymSpace d m | (∀ j < k, ω' j = ω j) ∧ ∀ i : Fin d, ω' k i ∈ A i} ≤
      ENNReal.ofReal
        ((∏ j ∈ Finset.range k, (m j : ℝ)⁻¹) ^ d *
          (∏ i : Fin d, ((A i).card : ℝ)) * ((m k : ℝ)⁻¹) ^ d) := by
  classical
  let t : ∀ j : ℕ, Set (Fin d → Fin (m j)) := fun j ↦
    if h : j = k then h ▸ (Fintype.piFinset A : Set (Fin d → Fin (m k))) else {ω j}
  have ht_meas : ∀ j ∈ Finset.range (k + 1), MeasurableSet (t j) := fun j _ ↦
    (Set.toFinite (t j)).measurableSet
  have hsub : {ω' : SymSpace d m | (∀ j < k, ω' j = ω j) ∧ ∀ i : Fin d, ω' k i ∈ A i} ⊆
      (Finset.range (k + 1) : Set ℕ).pi t := by
    intro ω' ⟨hprev, hA⟩ j hj
    rw [Finset.mem_coe, Finset.mem_range] at hj
    dsimp [t]; split_ifs with hjk
    · subst hjk; exact Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr hA)
    · exact Set.mem_singleton_iff.mpr (hprev j (by omega))
  refine (MeasureTheory.measure_mono hsub).trans_eq ?_
  rw [treeMeasure, MeasureTheory.Measure.infinitePi_pi _ ht_meas, Finset.prod_range_succ]
  have hhead : (∏ j ∈ Finset.range k, levelMeasure d (hm j) (t j)) =
      ENNReal.ofReal ((∏ j ∈ Finset.range k, (m j : ℝ)⁻¹) ^ d) := by
    rw [← prod_levelMeasure_singleton d hm k ω]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    dsimp [t]; split_ifs with hjk
    · exact absurd hjk (Finset.mem_range.mp hj).ne
    · rfl
  have htk : t k = (Fintype.piFinset A : Set (Fin d → Fin (m k))) := by
    dsimp [t]; split_ifs with hjk
    · rfl
    · exact absurd rfl hjk
  rw [hhead, htk, levelMeasure_coe_finset d (hm k), Fintype.card_piFinset, Nat.cast_prod,
    ← ENNReal.ofReal_mul (pow_nonneg (Finset.prod_nonneg
      fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) d), mul_assoc]

/-! ### Coordinate-product coding map and asymptotic cylinder scaling -/

private lemma min_cyl_bound_le_rpow {d : ℕ} {M w r s : ℝ}
    (hw : 0 < w) (hr : 0 < r) (hs0 : 0 < s) (hsd : s ≤ d) (hM : M ≤ w ^ s) :
    M ≤ (52 : ℝ) ^ d * r ^ s ∨ (52 : ℝ) ^ d * M * (r / w) ^ d ≤ (52 : ℝ) ^ d * r ^ s := by
  have hc1 : (1 : ℝ) ≤ (52 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  rcases le_or_gt w r with hwr | hrw
  · left
    calc M ≤ w ^ s := hM
      _ ≤ r ^ s := Real.rpow_le_rpow hw.le hwr hs0.le
      _ = 1 * r ^ s := (one_mul _).symm
      _ ≤ (52 : ℝ) ^ d * r ^ s := mul_le_mul_of_nonneg_right hc1 (Real.rpow_nonneg hr.le s)
  · right
    have hrw_pos : 0 < r / w := div_pos hr hw
    have hpow_le : (r / w) ^ d ≤ (r / w) ^ s := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hrw_pos (div_le_one_of_le₀ hrw.le hw.le) hsd
    have hprod_le : M * (r / w) ^ d ≤ r ^ s := by
      calc M * (r / w) ^ d
          ≤ w ^ s * (r / w) ^ d := mul_le_mul_of_nonneg_right hM (pow_nonneg hrw_pos.le d)
        _ ≤ w ^ s * (r / w) ^ s := mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg hw.le s)
        _ = (w * (r / w)) ^ s := (Real.mul_rpow hw.le hrw_pos.le).symm
        _ = r ^ s := by rw [mul_div_cancel₀ r hw.ne']
    calc (52 : ℝ) ^ d * M * (r / w) ^ d = (52 : ℝ) ^ d * (M * (r / w) ^ d) := by ring
      _ ≤ (52 : ℝ) ^ d * r ^ s := mul_le_mul_of_nonneg_left hprod_le (by positivity)

section MultiDimCantor

variable {d : ℕ} {Q : ℕ → ℕ} {τ : ℝ} {a b : Fin d → ℝ}

private noncomputable def cantorMap (θ : EuclideanSpace ℝ (Fin d)) (hQ : IsRapidSeq Q τ)
    (hab : ∀ i : Fin d, 8 ≤ (b i - a i) * (Q 0 : ℝ)) (ω : SymSpace d (branchCount Q τ)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ coordLim (θ i) hQ (hab i) (fun n ↦ ω n i)

private lemma dist_cantorMap_le_of_eq_le (θ : EuclideanSpace ℝ (Fin d)) (hQ : IsRapidSeq Q τ)
    (hab : ∀ i : Fin d, 8 ≤ (b i - a i) * (Q 0 : ℝ))
    {ω ω' : SymSpace d (branchCount Q τ)} {n : ℕ} (h : ∀ k ≤ n, ω k = ω' k) :
    dist (cantorMap θ hQ hab ω) (cantorMap θ hQ hab ω') ≤
      Real.sqrt (d : ℝ) * (2 * halfWidth Q τ n) := by
  have h2ρ : 0 ≤ 2 * halfWidth Q τ n := mul_nonneg zero_le_two (halfWidth_pos hQ n).le
  rw [EuclideanSpace.dist_eq]
  have hsum : (∑ i : Fin d, dist ((cantorMap θ hQ hab ω) i) ((cantorMap θ hQ hab ω') i) ^ 2) ≤
      (Real.sqrt (d : ℝ) * (2 * halfWidth Q τ n)) ^ 2 := by
    calc (∑ i : Fin d, dist ((cantorMap θ hQ hab ω) i) ((cantorMap θ hQ hab ω') i) ^ 2)
        ≤ ∑ _ : Fin d, (2 * halfWidth Q τ n) ^ 2 := Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ dist_nonneg (by
            rw [Real.dist_eq]
            exact abs_coordLim_sub_le_of_eq_le (θ i) hQ (hab i) fun k hk ↦ congrFun (h k hk) i) 2
      _ = (Real.sqrt (d : ℝ) * (2 * halfWidth Q τ n)) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [mul_pow (Real.sqrt (d : ℝ)), Real.sq_sqrt (Nat.cast_nonneg d)]
  exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) h2ρ))

private lemma continuous_cantorMap (θ : EuclideanSpace ℝ (Fin d)) (hQ : IsRapidSeq Q τ)
    (hab : ∀ i : Fin d, 8 ≤ (b i - a i) * (Q 0 : ℝ)) (hτ : 0 < τ)
    (hQ_mono : ∀ n : ℕ, Q n < Q (n + 1)) :
    Continuous (cantorMap θ hQ hab) := by
  rw [continuous_iff_continuousAt]
  intro ω; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  have htend : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (d : ℝ) * (2 * halfWidth Q τ n))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      ((tendsto_halfWidth_zero hτ hQ_mono).const_mul 2).const_mul (Real.sqrt (d : ℝ))
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  have hnhds : (Set.pi (Finset.range (n + 1) : Set ℕ)
      fun k ↦ ({ω k} : Set (Fin d → Fin (branchCount Q τ k)))) ∈ nhds ω :=
    set_pi_mem_nhds (Finset.finite_toSet _) fun k _ ↦ mem_nhds_discrete.mpr rfl
  refine Filter.mem_of_superset hnhds fun ω' hω' ↦
    (dist_cantorMap_le_of_eq_le θ hQ hab fun k hk ↦ ?_).trans_lt hn
  exact Set.mem_singleton_iff.mp
    (hω' k (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))))

private lemma preimage_ball_cantorMap_subset (θ : EuclideanSpace ℝ (Fin d)) (hQ : IsRapidSeq Q τ)
    (hab : ∀ i : Fin d, 8 ≤ (b i - a i) * (Q 0 : ℝ)) (hQ_mono : ∀ n : ℕ, Q n < Q (n + 1))
    (ω : SymSpace d (branchCount Q τ)) {k : ℕ} (hk : 1 ≤ k) {r : ℝ}
    (hr_lo : 1 / (8 * (Q k : ℝ)) ≤ r) (hr_hi : r < 1 / (8 * (Q (k - 1) : ℝ))) :
    ∃ A : Fin d → Finset (Fin (branchCount Q τ k)),
      (∀ i : Fin d, ((A i).card : ℝ) ≤ 26 * r * (Q k : ℝ)) ∧
        cantorMap θ hQ hab ⁻¹' Metric.ball (cantorMap θ hQ hab ω) r ⊆
          {ω' : SymSpace d (branchCount Q τ) |
            (∀ j < k, ω' j = ω j) ∧ ∀ i : Fin d, ω' k i ∈ A i} := by
  classical
  have hex := fun i : Fin d ↦ exists_finset_branch_hit_card_le (θ i) hQ (hab i) (fun n ↦ ω n i) k
    ((cantorMap θ hQ hab ω) i) hr_lo
  choose A hA_card hA_mem using hex
  refine ⟨A, hA_card, fun ω' hω' ↦ ?_⟩
  rw [Set.mem_preimage, Metric.mem_ball] at hω'
  have hcoord_lt : ∀ i : Fin d,
      |coordLim (θ i) hQ (hab i) (fun n ↦ ω' n i) - (cantorMap θ hQ hab ω) i| < r := fun i ↦ by
    have hle := PiLp.norm_apply_le (cantorMap θ hQ hab ω' - cantorMap θ hQ hab ω) i
    rw [← dist_eq_norm] at hle; exact hle.trans_lt hω'
  have hprev : ∀ j < k, ω' j = ω j := by
    by_contra hnot; push Not at hnot
    obtain ⟨j₀, hj₀_lt, hj₀_ne⟩ := hnot
    have hex_ne : ∃ j : ℕ, ω' j ≠ ω j := ⟨j₀, hj₀_ne⟩
    let j : ℕ := Nat.find hex_ne
    have hj_lt : j < k := lt_of_le_of_lt (Nat.find_min' hex_ne hj₀_ne) hj₀_lt
    have hj_min : ∀ t < j, ω' t = ω t := fun t ht ↦ not_not.mp (Nat.find_min hex_ne ht)
    obtain ⟨i, hi_ne⟩ := Function.ne_iff.mp (Nat.find_spec hex_ne)
    have hsep := one_div_eight_mul_lt_abs_coordLim_sub (θ i) hQ (hab i)
      (fun t ht ↦ congrFun (hj_min t ht) i) hi_ne
    have hQj_le : (Q j : ℝ) ≤ (Q (k - 1) : ℝ) :=
      Nat.cast_le.mpr ((strictMono_nat_of_lt_succ hQ_mono).monotone (by omega : j ≤ k - 1))
    have hQj_pos := q_pos_of_rapid hQ j
    have hdiv_le : 1 / (8 * (Q (k - 1) : ℝ)) ≤ 1 / (8 * (Q j : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hlt_r := hcoord_lt i
    change |coordLim (θ i) hQ (hab i) (fun n ↦ ω' n i) -
      coordLim (θ i) hQ (hab i) (fun n ↦ ω n i)| < r at hlt_r
    linarith
  exact ⟨hprev,
    fun i ↦ hA_mem i (fun n ↦ ω' n i) (fun j hj ↦ congrFun (hprev j hj) i) (hcoord_lt i)⟩

private lemma map_treeMeasure_cantorMap_ball_le (θ : EuclideanSpace ℝ (Fin d)) (hQ : IsRapidSeq Q τ)
    (hab : ∀ i : Fin d, 8 ≤ (b i - a i) * (Q 0 : ℝ)) (hQ_mono : ∀ n : ℕ, Q n < Q (n + 1))
    (hΦ_cont : Continuous (cantorMap θ hQ hab)) {s : ℝ} (hs_pos : 0 < s) (hs_le : s ≤ d) {l₀ : ℕ}
    (hl₀ : ∀ l : ℕ, l₀ ≤ l →
      (∏ j ∈ Finset.range (l + 1), (branchCount Q τ j : ℝ)⁻¹) ^ d ≤
        ((Q l : ℝ) ^ (-(τ + 1))) ^ s)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Set.range (cantorMap θ hQ hab))
    {r : ℝ} (hr_pos : 0 < r) (hr_le : r ≤ 1 / (8 * (Q (l₀ + 1) : ℝ))) :
    (treeMeasure d (two_le_branchCount hQ)).map (cantorMap θ hQ hab) (Metric.ball x r) ≤
      ENNReal.ofReal ((52 : ℝ) ^ d * r ^ s) := by
  classical
  obtain ⟨ω, rfl⟩ := hx
  let g : ℕ → ℝ := fun k ↦ 1 / (8 * (Q k : ℝ))
  have hg_tend : Filter.Tendsto g Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_of_lt_succ hQ_mono).const_mul_atTop (by norm_num))
  have hg_anti : StrictAnti g := strictAnti_nat_of_succ_lt fun k ↦
    one_div_lt_one_div_of_lt (mul_pos (by norm_num) (q_pos_of_rapid hQ k))
      (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (hQ_mono k)) (by norm_num))
  obtain ⟨K, hK⟩ := (hg_tend.eventually (gt_mem_nhds hr_pos)).exists
  have hex_k : ∃ k : ℕ, g k ≤ r := ⟨K, hK.le⟩
  let k : ℕ := Nat.find hex_k
  have hgk_le : g k ≤ r := Nat.find_spec hex_k
  have hk₀_le : l₀ + 1 ≤ k := by
    by_contra hlt
    have hgk : g (l₀ + 1) < g k := hg_anti (not_le.mp hlt)
    change r ≤ g (l₀ + 1) at hr_le; linarith
  have hk1 : 1 ≤ k := Nat.le_trans (Nat.succ_pos l₀) hk₀_le
  have hr_lt_prev : r < g (k - 1) :=
    not_le.mp (Nat.find_min hex_k (Nat.sub_lt hk1 zero_lt_one))
  obtain ⟨A, hA_card, hpre_sub⟩ :=
    preimage_ball_cantorMap_subset θ hQ hab hQ_mono ω hk1 hgk_le hr_lt_prev
  rw [MeasureTheory.Measure.map_apply hΦ_cont.measurable Metric.isOpen_ball.measurableSet]
  let M : ℝ := (∏ j ∈ Finset.range k, (branchCount Q τ j : ℝ)⁻¹) ^ d
  have hM_nonneg : 0 ≤ M :=
    pow_nonneg (Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) d
  let w : ℝ := (Q (k - 1) : ℝ) ^ (-(τ + 1))
  have hQk1_pos := q_pos_of_rapid hQ (k - 1)
  have hw_pos : 0 < w := Real.rpow_pos_of_pos hQk1_pos _
  have hM_le_w : M ≤ w ^ s := by
    have hk_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk1
    simpa only [M, w, hk_eq] using hl₀ (k - 1) (by omega)
  rcases min_cyl_bound_le_rpow hw_pos hr_pos hs_pos hs_le hM_le_w with hcase1 | hcase2
  · calc treeMeasure d (two_le_branchCount hQ)
          (cantorMap θ hQ hab ⁻¹' Metric.ball (cantorMap θ hQ hab ω) r)
        ≤ treeMeasure d (two_le_branchCount hQ)
            {ω' : SymSpace d (branchCount Q τ) | ∀ j < k, ω' j = ω j} :=
          MeasureTheory.measure_mono fun ω' hω' ↦ (hpre_sub hω').1
      _ = ENNReal.ofReal M := treeMeasure_cyl_le d (two_le_branchCount hQ) k ω
      _ ≤ ENNReal.ofReal ((52 : ℝ) ^ d * r ^ s) := ENNReal.ofReal_le_ofReal hcase1
  · have hcoord : ∀ i : Fin d,
        ((A i).card : ℝ) * (branchCount Q τ k : ℝ)⁻¹ ≤ 52 * (r / w) := fun i ↦ by
      have hm_le : (Q k : ℝ) / (2 * (Q (k - 1) : ℝ) ^ (τ + 1)) ≤ branchCount Q τ k := by
        simpa only [Nat.sub_add_cancel hk1] using div_le_branchCount_succ Q τ (k - 1)
      have hQk_pos := q_pos_of_rapid hQ k
      have hinv := inv_anti₀ (div_pos hQk_pos
        (mul_pos two_pos (Real.rpow_pos_of_pos hQk1_pos (τ + 1)))) hm_le
      rw [inv_div] at hinv
      have hmul := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ 26 * r * (Q k : ℝ))
      rw [show 26 * r * (Q k : ℝ) * (2 * (Q (k - 1) : ℝ) ^ (τ + 1) / (Q k : ℝ)) =
        52 * (r / w) by dsimp [w]; rw [Real.rpow_neg hQk1_pos.le]; field_simp [hQk_pos.ne']; ring]
        at hmul
      exact (mul_le_mul_of_nonneg_right (hA_card i) (inv_nonneg.mpr (Nat.cast_nonneg _))).trans hmul
    have hprod : (∏ i : Fin d, ((A i).card : ℝ)) * ((branchCount Q τ k : ℝ)⁻¹) ^ d ≤
        (52 * (r / w)) ^ d := by
      let f : Fin d → ℝ := fun i ↦ ((A i).card : ℝ) * (branchCount Q τ k : ℝ)⁻¹
      have hle : (∏ i : Fin d, f i) ≤ ∏ _ : Fin d, (52 * (r / w)) := by
        gcongr with i
        exact hcoord i
      calc (∏ i : Fin d, ((A i).card : ℝ)) * ((branchCount Q τ k : ℝ)⁻¹) ^ d
          = ∏ i : Fin d, (((A i).card : ℝ) * (branchCount Q τ k : ℝ)⁻¹) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ∏ _ : Fin d, (52 * (r / w)) := hle
        _ = (52 * (r / w)) ^ d := by simp [Finset.prod_const]
    have hstep_alg : M * (∏ i : Fin d, ((A i).card : ℝ)) * ((branchCount Q τ k : ℝ)⁻¹) ^ d ≤
        (52 : ℝ) ^ d * M * (r / w) ^ d := by
      calc M * (∏ i : Fin d, ((A i).card : ℝ)) * ((branchCount Q τ k : ℝ)⁻¹) ^ d
          = M * ((∏ i : Fin d, ((A i).card : ℝ)) * ((branchCount Q τ k : ℝ)⁻¹) ^ d) := by ring
        _ ≤ M * (52 * (r / w)) ^ d := mul_le_mul_of_nonneg_left hprod hM_nonneg
        _ = (52 : ℝ) ^ d * M * (r / w) ^ d := by rw [mul_pow]; ring
    calc treeMeasure d (two_le_branchCount hQ)
          (cantorMap θ hQ hab ⁻¹' Metric.ball (cantorMap θ hQ hab ω) r)
        ≤ treeMeasure d (two_le_branchCount hQ)
            {ω' : SymSpace d (branchCount Q τ) |
              (∀ j < k, ω' j = ω j) ∧ ∀ i : Fin d, ω' k i ∈ A i} :=
          MeasureTheory.measure_mono hpre_sub
      _ ≤ ENNReal.ofReal
            (M * (∏ i : Fin d, ((A i).card : ℝ)) * ((branchCount Q τ k : ℝ)⁻¹) ^ d) :=
          treeMeasure_cyl_and_finset_le d (two_le_branchCount hQ) k ω A
      _ ≤ ENNReal.ofReal ((52 : ℝ) ^ d * r ^ s) :=
          ENNReal.ofReal_le_ofReal (hstep_alg.trans hcase2)

end MultiDimCantor

private lemma prod_inv_branchCount_le {Q : ℕ → ℕ} {τ : ℝ} (hQ : IsRapidSeq Q τ) (l : ℕ) :
    (∏ j ∈ Finset.range (l + 1), (branchCount Q τ j : ℝ)⁻¹) ≤
      (2 : ℝ) ^ l * (Q 0 : ℝ) * ((Q l : ℝ)⁻¹) * ∏ j ∈ Finset.range l, (Q j : ℝ) ^ τ := by
  induction l with
  | zero =>
    rw [Finset.prod_range_one, Finset.prod_range_zero]
    simp only [branchCount, pow_zero, one_mul, mul_inv_cancel₀ (q_pos_of_rapid hQ 0).ne', mul_one]
    norm_num
  | succ l ih =>
    have hQl_pos := q_pos_of_rapid hQ l
    have hden_pos : 0 < 2 * (Q l : ℝ) ^ (τ + 1) :=
      mul_pos two_pos (Real.rpow_pos_of_pos hQl_pos (τ + 1))
    have hstep_inv : (branchCount Q τ (l + 1) : ℝ)⁻¹ ≤
        2 * (Q l : ℝ) * (Q l : ℝ) ^ τ * ((Q (l + 1) : ℝ)⁻¹) := by
      have hinv := inv_anti₀ (div_pos (q_pos_of_rapid hQ (l + 1)) hden_pos)
        (div_le_branchCount_succ Q τ l)
      rw [inv_div, Real.rpow_add_one hQl_pos.ne' τ, div_eq_mul_inv] at hinv
      exact hinv.trans_eq (by ring)
    have hrhs_nonneg : 0 ≤ (2 : ℝ) ^ l * (Q 0 : ℝ) * ((Q l : ℝ)⁻¹) *
        ∏ j ∈ Finset.range l, (Q j : ℝ) ^ τ :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _))
        (inv_nonneg.mpr hQl_pos.le))
        (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) τ)
    calc (∏ j ∈ Finset.range (l + 1 + 1), (branchCount Q τ j : ℝ)⁻¹)
        = (∏ j ∈ Finset.range (l + 1), (branchCount Q τ j : ℝ)⁻¹) *
            (branchCount Q τ (l + 1) : ℝ)⁻¹ := Finset.prod_range_succ _ (l + 1)
      _ ≤ ((2 : ℝ) ^ l * (Q 0 : ℝ) * ((Q l : ℝ)⁻¹) * ∏ j ∈ Finset.range l, (Q j : ℝ) ^ τ) *
            (2 * (Q l : ℝ) * (Q l : ℝ) ^ τ * ((Q (l + 1) : ℝ)⁻¹)) :=
          mul_le_mul ih hstep_inv (inv_nonneg.mpr (Nat.cast_nonneg _)) hrhs_nonneg
      _ = (2 : ℝ) ^ (l + 1) * (Q 0 : ℝ) * ((Q l : ℝ)⁻¹ * (Q l : ℝ)) *
            ((Q (l + 1) : ℝ)⁻¹) * ((∏ j ∈ Finset.range l, (Q j : ℝ) ^ τ) * (Q l : ℝ) ^ τ) := by
          rw [pow_succ]; ring
      _ = (2 : ℝ) ^ (l + 1) * (Q 0 : ℝ) * ((Q (l + 1) : ℝ)⁻¹) *
            ∏ j ∈ Finset.range (l + 1), (Q j : ℝ) ^ τ := by
          rw [inv_mul_cancel₀ hQl_pos.ne', mul_one, ← Finset.prod_range_succ]

private lemma one_lt_logGrowthLiminf_of_tau {q : ℕ → ℕ} {τ : ℝ} (hτ : 0 < τ)
    (hh : ((τ + 1 : ℝ) : EReal) < logGrowthLiminf q) :
    (1 : EReal) < logGrowthLiminf q := by
  have h1 : (1 : EReal) < ((τ + 1 : ℝ) : EReal) := by
    exact_mod_cast (by linarith : (1 : ℝ) < τ + 1)
  exact h1.trans hh

private lemma eventually_cylMass_le_rpow {d : ℕ} (hd : 0 < d) {q : ℕ → ℕ} {τ : ℝ} {N : ℕ}
    (hq : ∀ j : ℕ, 1 ≤ j → 1 ≤ q j) (hτ : 0 < τ)
    (hh : ((τ + 1 : ℝ) : EReal) < logGrowthLiminf q)
    (hN : 1 ≤ N) (hQ : IsRapidSeq (fun n ↦ q (N + n)) τ)
    {s : ℝ} (hs : s < (d : ℝ) * (1 - τ * cumLogRatioLimsup q) / (τ + 1)) :
    ∃ l₀ : ℕ, ∀ l : ℕ, l₀ ≤ l →
      (∏ j ∈ Finset.range (l + 1),
        (branchCount (fun n ↦ q (N + n)) τ j : ℝ)⁻¹) ^ d ≤
        ((q (N + l) : ℝ) ^ (-(τ + 1))) ^ s := by
  have hh1 := one_lt_logGrowthLiminf_of_tau hτ hh
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let δ : ℝ := (d : ℝ) * (1 - τ * cumLogRatioLimsup q) - s * (τ + 1)
  have hδ_pos : 0 < δ := by
    have hlt := (lt_div_iff₀ (by linarith : 0 < τ + 1)).mp hs; dsimp [δ]; linarith
  let ε : ℝ := δ / (3 * (d : ℝ))
  have hε_pos : 0 < ε := div_pos hδ_pos (by positivity)
  have hlim_ev : ∀ᶠ J : ℕ in Filter.atTop, cumLogRatio q J < cumLogRatioLimsup q + ε / τ := by
    rw [cumLogRatioLimsup_def]
    exact Filter.eventually_lt_of_limsup_lt (by linarith [div_pos hε_pos hτ])
      (isBoundedUnder_le_cumLogRatio hq hh1)
  have hdiv1_ev : ∀ᶠ J : ℕ in Filter.atTop, Real.log 2 * ((J : ℝ) / Real.log (q J)) < ε := by
    have ht := (tendsto_div_log_atTop_zero hq hh1).const_mul (Real.log 2)
    rw [mul_zero] at ht; exact ht.eventually (gt_mem_nhds hε_pos)
  have hdiv2_ev : ∀ᶠ J : ℕ in Filter.atTop, Real.log (q N) / Real.log (q J) < ε :=
    ((tendsto_const_nhds (x := Real.log (q N))).div_atTop
      (tendsto_log_atTop_of_one_lt_logGrowthLiminf hq hh1)).eventually (gt_mem_nhds hε_pos)
  obtain ⟨l₀, hl₀⟩ := Filter.eventually_atTop.mp
    ((Filter.tendsto_add_atTop_nat N).eventually (hlim_ev.and (hdiv1_ev.and hdiv2_ev)))
  refine ⟨l₀, fun l hl ↦ ?_⟩
  obtain ⟨hcum_lt, hlog2_lt, hlogN_lt⟩ := hl₀ l hl
  rw [Nat.add_comm l N] at hcum_lt hlog2_lt hlogN_lt
  let Q : ℕ → ℕ := fun n ↦ q (N + n)
  have hQl_pos : (0 : ℝ) < Q l := q_pos_of_rapid hQ l
  have hQ0_pos : (0 : ℝ) < Q 0 := q_pos_of_rapid hQ 0
  have hlogQl_pos : 0 < Real.log (q (N + l)) :=
    Real.log_pos (by exact_mod_cast (Nat.lt_of_lt_of_le one_lt_two (hQ l).1))
  let B1 : ℝ := (2 : ℝ) ^ l * (Q 0 : ℝ) * ((Q l : ℝ)⁻¹) * ∏ j ∈ Finset.range l, (Q j : ℝ) ^ τ
  have hB1_pos : 0 < B1 :=
    mul_pos (mul_pos (mul_pos (by positivity) hQ0_pos) (inv_pos.mpr hQl_pos))
      (Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (q_pos_of_rapid hQ j) τ)
  refine (pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _))
    (prod_inv_branchCount_le hQ l) d).trans ?_
  have hsum_log : (∑ j ∈ Finset.range l, Real.log (Q j)) ≤
      cumLogRatio q (N + l) * Real.log (q (N + l)) := by
    have hshift : (∑ j ∈ Finset.range l, Real.log (Q j)) =
        ∑ i ∈ Finset.Ico N (N + l), Real.log (q i) := by
      rw [Finset.range_eq_Ico]
      simpa only [Q, zero_add, Nat.add_comm l N] using
        Finset.sum_Ico_add (fun i ↦ Real.log (q i)) 0 l N
    have hinit_nonneg : 0 ≤ ∑ i ∈ Finset.Ico 1 N, Real.log (q i) :=
      Finset.sum_nonneg fun i hi ↦
        Real.log_nonneg (by exact_mod_cast hq i (Finset.mem_Ico.mp hi).1)
    have htotal : (∑ i ∈ Finset.Ico 1 N, Real.log (q i)) +
        (∑ i ∈ Finset.Ico N (N + l), Real.log (q i)) =
        cumLogRatio q (N + l) * Real.log (q (N + l)) := by
      rw [Finset.sum_Ico_consecutive _ hN (Nat.le_add_right N l), cumLogRatio_def,
        div_mul_cancel₀ _ hlogQl_pos.ne']
    linarith
  have hlogB1 : Real.log (B1 ^ d) =
      (d : ℝ) * ((l : ℝ) * Real.log 2 + Real.log (q N) - Real.log (q (N + l)) +
        τ * ∑ j ∈ Finset.range l, Real.log (Q j)) := by
    have hprod_pos : ∀ j ∈ Finset.range l, (0 : ℝ) < (Q j : ℝ) ^ τ := fun j _ ↦
      Real.rpow_pos_of_pos (q_pos_of_rapid hQ j) τ
    rw [Real.log_pow, Real.log_mul (by positivity) (Finset.prod_pos hprod_pos).ne',
      Real.log_mul (by positivity) (inv_pos.mpr hQl_pos).ne',
      Real.log_mul (by positivity) hQ0_pos.ne', Real.log_pow, Real.log_inv,
      Real.log_prod fun j hj ↦ (hprod_pos j hj).ne']
    have hrpow_sum : (∑ j ∈ Finset.range l, Real.log ((Q j : ℝ) ^ τ)) =
        τ * ∑ j ∈ Finset.range l, Real.log (Q j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.log_rpow (q_pos_of_rapid hQ j), mul_comm]
    rw [hrpow_sum]; dsimp [Q]; ring
  have hl_le : (l : ℝ) * Real.log 2 ≤ ((N + l : ℕ) : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_left l N)) (Real.log_nonneg one_le_two)
  have hlog2_mul : ((N + l : ℕ) : ℝ) * Real.log 2 < ε * Real.log (q (N + l)) := by
    have h : Real.log 2 * ((N + l : ℕ) : ℝ) / Real.log (q (N + l)) < ε := by rwa [mul_div_assoc]
    linarith [(div_lt_iff₀ hlogQl_pos).mp h]
  have hlogN_mul : Real.log (q N) < ε * Real.log (q (N + l)) :=
    (div_lt_iff₀ hlogQl_pos).mp hlogN_lt
  have hτ_cum : τ * cumLogRatio q (N + l) < τ * cumLogRatioLimsup q + ε := by
    have h := mul_lt_mul_of_pos_left hcum_lt hτ
    rwa [mul_add, mul_div_cancel₀ _ hτ.ne'] at h
  have hτ_sum : τ * (∑ j ∈ Finset.range l, Real.log (Q j)) ≤
      (τ * cumLogRatioLimsup q + ε) * Real.log (q (N + l)) :=
    (mul_le_mul_of_nonneg_left hsum_log hτ.le).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hτ_cum.le hlogQl_pos.le)
  have htarget_pos : 0 < ((q (N + l) : ℝ) ^ (-(τ + 1))) ^ s :=
    Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hQl_pos _) s
  have hlog_target : Real.log (((q (N + l) : ℝ) ^ (-(τ + 1))) ^ s) =
      -s * (τ + 1) * Real.log (q (N + l)) := by
    rw [Real.log_rpow (Real.rpow_pos_of_pos hQl_pos _), Real.log_rpow hQl_pos]; ring
  rw [← Real.log_le_log_iff (pow_pos hB1_pos d) htarget_pos, hlogB1, hlog_target]
  have h3ε : 3 * (d : ℝ) * ε = δ := by dsimp [ε]; field_simp [hd_pos.ne']
  nlinarith

/-! ### Main Hausdorff dimension lower bounds -/

/-- $d$-dimensional coordinate-product tail Cantor–Frostman lower bound: if $q_j \ge 1$ for all
$j \ge 1$, $\tau > 0$, $\tau + 1 < \mathrm{logGrowthLiminf}(q)$, $N \ge 1$, $q_N^\tau > 2$,
$4 q_j^{\tau + 1} \le q_{j+1}$ for all $j \ge N$, and $(b_i - a_i) q_N \ge 8$ for all
$1 \le i \le d$, then every set $S \subseteq \mathbb{R}^d$ containing
$\{x \in \prod_{i=1}^d (a_i, b_i) : \|q_j x_i - \theta_i\| < q_j^{-\tau} \text{ for all } j \ge N,
\, 1 \le i \le d\}$ has Hausdorff dimension at least
$\frac{d (1 - \tau \, \mathrm{cumLogRatioLimsup}(q))}{\tau + 1}$. -/
theorem le_dimH_of_tail_box_subset
    {d : ℕ} {q : ℕ → ℕ} {θ : EuclideanSpace ℝ (Fin d)} {τ : ℝ} {N : ℕ}
    {a b : Fin d → ℝ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hq : ∀ j : ℕ, 1 ≤ j → 1 ≤ q j) (hτ : 0 < τ)
    (hh : ((τ + 1 : ℝ) : EReal) < logGrowthLiminf q)
    (hN : 1 ≤ N) (hqNτ : 2 < (q N : ℝ) ^ τ)
    (hstep : ∀ j : ℕ, N ≤ j → 4 * (q j : ℝ) ^ (τ + 1) ≤ (q (j + 1) : ℝ))
    (hab : ∀ i : Fin d, 8 ≤ (b i - a i) * (q N : ℝ))
    (hsub : {x : EuclideanSpace ℝ (Fin d) |
      (∀ i : Fin d, x i ∈ Set.Ioo (a i) (b i)) ∧
        ∀ j : ℕ, N ≤ j → ∀ i : Fin d,
          Real.distInt ((q j : ℝ) * x i - θ i) < (q j : ℝ) ^ (-τ)} ⊆ S) :
    ENNReal.ofReal ((d : ℝ) * (1 - τ * cumLogRatioLimsup q) / (τ + 1)) ≤ dimH S := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  let Q : ℕ → ℕ := fun n ↦ q (N + n)
  have hQ_all : ∀ n : ℕ, 2 ≤ Q n ∧ 2 < (Q n : ℝ) ^ τ ∧ Q n < Q (n + 1) := fun n ↦ by
    simpa only [Q, Nat.add_assoc] using
      two_le_and_two_lt_rpow_of_tail_step hτ hqNτ hstep (Nat.le_add_right N n)
  have hQ : IsRapidSeq Q τ := fun n ↦ ⟨(hQ_all n).1, (hQ_all n).2.1, by
    simpa only [Q, Nat.add_assoc] using hstep (N + n) (Nat.le_add_right N n)⟩
  have hQ_mono : ∀ n : ℕ, Q n < Q (n + 1) := fun n ↦ (hQ_all n).2.2
  have habQ : ∀ i : Fin d, 8 ≤ (b i - a i) * (Q 0 : ℝ) := by
    simpa only [Q, Nat.add_zero] using hab
  let Φ := cantorMap θ hQ habQ
  have hΦ_cont : Continuous Φ := continuous_cantorMap θ hQ habQ hτ hQ_mono
  let F : Set (EuclideanSpace ℝ (Fin d)) := Set.range Φ
  have hFS : F ⊆ S := by
    rintro _ ⟨ω, rfl⟩
    refine hsub ⟨fun i ↦ coordLim_mem_Ioo (θ i) hQ (habQ i) (fun n ↦ ω n i), fun j hj i ↦ ?_⟩
    have hj_eq : N + (j - N) = j := Nat.add_sub_of_le hj
    dsimp [Φ, cantorMap]
    simpa only [Q, hj_eq] using distInt_coordLim_lt (θ i) hQ (habQ i) (fun n ↦ ω n i) (j - N)
  let μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)) :=
    (treeMeasure d (two_le_branchCount hQ)).map Φ
  have : MeasureTheory.IsProbabilityMeasure μ :=
    (MeasureTheory.Measure.isProbabilityMeasure_map_iff hΦ_cont.measurable.aemeasurable).mpr
      inferInstance
  have hF_meas : MeasurableSet F := (isCompact_range hΦ_cont).isClosed.measurableSet
  have hsupp : μ Fᶜ = 0 := by
    rw [MeasureTheory.Measure.map_apply hΦ_cont.measurable hF_meas.compl]; simp [F]
  let sStar : ℝ := (d : ℝ) * (1 - τ * cumLogRatioLimsup q) / (τ + 1)
  have hh1 := one_lt_logGrowthLiminf_of_tau hτ hh
  have hcum_nonneg : 0 ≤ cumLogRatioLimsup q :=
    (cumLogRatioLiminf_nonneg hq hh1).trans (cumLogRatioLiminf_le_cumLogRatioLimsup hq hh1)
  have hsStar_pos : 0 < sStar :=
    div_pos (mul_pos (Nat.cast_pos.mpr hd) (pos_one_sub_mul_cumLogRatioLimsup hτ hq hh))
      (by linarith)
  have hsStar_lt_d : sStar < d := by
    dsimp [sStar]; rw [div_lt_iff₀ (by linarith : 0 < τ + 1)]
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    nlinarith [mul_nonneg hτ.le hcum_nonneg]
  refine (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_).trans (dimH_mono hFS)
  by_cases hεs : (ε : ℝ) < sStar
  · let s : ℝ := sStar - (ε : ℝ)
    have hs_pos : 0 < s := sub_pos.mpr hεs
    have hs_lt : s < sStar := sub_lt_self sStar (NNReal.coe_pos.mpr hε)
    obtain ⟨l₀, hl₀⟩ := eventually_cylMass_le_rpow hd hq hτ hh hN hQ hs_lt
    have hr₀_pos : 0 < 1 / (8 * (Q (l₀ + 1) : ℝ)) :=
      one_div_pos.mpr (mul_pos (by norm_num) (q_pos_of_rapid hQ (l₀ + 1)))
    have hdim_s : ENNReal.ofReal s ≤ dimH F :=
      ofReal_le_dimH_of_isProbabilityMeasure_ball_le (μ := μ) hsupp
        (c := (52 : ℝ) ^ d) (by positivity) hr₀_pos fun _ hx _ hr_pos hr_le ↦
          map_treeMeasure_cantorMap_ball_le θ hQ habQ hQ_mono hΦ_cont hs_pos
            (hs_lt.le.trans hsStar_lt_d.le) hl₀ hx hr_pos hr_le
    calc ENNReal.ofReal sStar
        = ENNReal.ofReal (s + (ε : ℝ)) := by dsimp [s]; ring_nf
      _ = ENNReal.ofReal s + (ε : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add hs_pos.le ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      _ ≤ dimH F + (ε : ℝ≥0∞) := by gcongr
  · calc ENNReal.ofReal sStar
        ≤ (ε : ℝ≥0∞) := by
          simpa [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal (not_lt.mp hεs)
      _ ≤ dimH F + (ε : ℝ≥0∞) := le_add_self

/-- One-dimensional tail Cantor–Frostman Hausdorff dimension lower bound on $\mathbb{R}$: if
$q_j \ge 1$ for all $j \ge 1$, $\tau > 0$, $\tau + 1 < \mathrm{logGrowthLiminf}(q)$, $N \ge 1$,
$q_N^\tau > 2$, $4 q_j^{\tau + 1} \le q_{j+1}$ for all $j \ge N$, and $(b - a) q_N \ge 8$, then
every set $S \subseteq \mathbb{R}$ containing
$\{y \in (a, b) : \|q_j y - \vartheta\| < q_j^{-\tau} \text{ for all } j \ge N\}$ has Hausdorff
dimension at least $\frac{1 - \tau \, \mathrm{cumLogRatioLimsup}(q)}{\tau + 1}$. -/
theorem le_dimH_real_of_tail_Ioo_subset
    {q : ℕ → ℕ} {ϑ τ : ℝ} {N : ℕ} {a b : ℝ} {S : Set ℝ}
    (hq : ∀ j : ℕ, 1 ≤ j → 1 ≤ q j) (hτ : 0 < τ)
    (hh : ((τ + 1 : ℝ) : EReal) < logGrowthLiminf q)
    (hN : 1 ≤ N) (hqNτ : 2 < (q N : ℝ) ^ τ)
    (hstep : ∀ j : ℕ, N ≤ j → 4 * (q j : ℝ) ^ (τ + 1) ≤ (q (j + 1) : ℝ))
    (hab : 8 ≤ (b - a) * (q N : ℝ))
    (hsub : {y : ℝ | y ∈ Set.Ioo a b ∧
      ∀ j : ℕ, N ≤ j → Real.distInt ((q j : ℝ) * y - ϑ) < (q j : ℝ) ^ (-τ)} ⊆ S) :
    ENNReal.ofReal ((1 - τ * cumLogRatioLimsup q) / (τ + 1)) ≤ dimH S := by
  let g : ℝ → EuclideanSpace ℝ (Fin 1) := fun y ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ y
  have hg_lip : LipschitzWith 1 g :=
    LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
      rw [NNReal.coe_one, one_mul, EuclideanSpace.dist_eq, Fin.sum_univ_one]
      exact (Real.sqrt_sq dist_nonneg).le
  have h1d : ENNReal.ofReal (((1 : ℕ) : ℝ) * (1 - τ * cumLogRatioLimsup q) / (τ + 1)) ≤
      dimH (g '' S) := by
    refine le_dimH_of_tail_box_subset (θ := g ϑ) (a := fun _ ↦ a) (b := fun _ ↦ b)
      hq hτ hh hN hqNτ hstep (fun _ ↦ hab) fun x ⟨hx_box, hx_dist⟩ ↦ ?_
    have hx0 : x 0 ∈ S := hsub ⟨hx_box 0, fun j hj ↦ hx_dist j hj 0⟩
    refine ⟨x 0, hx0, ?_⟩
    ext i
    rw [Fin.eq_zero i]
  simpa only [Nat.cast_one, one_mul] using h1d.trans (hg_lip.dimH_image_le S)

end Papers.arxiv_2302_10379
