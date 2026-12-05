module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Ashwin, Andrea Ceni, "Transitions in
   echo index and dependence on input repetitions", arXiv:2309.04728,
   https://arxiv.org/abs/2309.04728v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.SymbolicDynamics.Subshift
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Bornology.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Input-Driven Dynamics, Two-Sided Dyadic Shift Metric, and Skew-Product Cocycles

This module formalizes the foundational setup of Section 1.1 of Peter Ashwin and Andrea Ceni,
"Transitions in echo index and dependence on input repetitions" (`arXiv:2309.04728`), connecting
input-driven discrete-time dynamical systems, two-sided symbolic dynamics over `ℤ`, the dyadic
metric on bi-infinite sequences, autonomous skew-product lifts, and forward/two-sided cocycles.

## Main declarations

* `dyadicSeriesSum`, `dyadicSeriesSum_one`, `dyadicSeries_tail_le`: two-sided dyadic series
  $\sum_{k \in \mathbb{Z}} a_k / 2^{|k|}$, exact sum $3$ for $a_k = 1$, and tail upper bound.
* `dyadicShiftDist`, `DyadicShiftSeq`, `instMetricSpaceDyadicShiftSeq`: two-sided shift metric
  $d(\mathbf{u}, \mathbf{v}) = \sum_{k \in \mathbb{Z}} d_U(u_k, v_k) / 2^{|k|}$ on bounded metric
  spaces.
* `dyadicShiftDist_shift_one_le`, `dyadicShiftDist_shift_neg_one_le`, `shiftHomeomorph`,
  `homeomorphPi`: Lipschitz bounds showing the two-sided shift is a homeomorphism and topological
  equivalence between `DyadicShiftSeq U` and the Tychonoff product topology on `ℤ → U`.
* `IsStronglyShiftInvariant`, `IsStronglyShiftInvariant.image_shift_int_eq`, `orbitClosure`,
  `isStronglyShiftInvariant_orbitClosure`: strong shift invariance
  $\sigma(\mathcal{V}) = \mathcal{V}$ and two-sided orbit closures
  $\mathcal{U}(\mathbf{u}) = \overline{\{\sigma^k(\mathbf{u}) : k \in \mathbb{Z}\}}$.
* `fiberMap`, `drivenStep`, `cocycle`, `cocycle_add`, `continuous_cocycle`: input-driven update
  steps, forward cocycle $\Phi_{n,\mathbf{u}}$, cocycle identity, and continuity.
* `skewMap`, `skewMapSubshift`, `skewMap_iterate`, `twoSidedCocycle`, `twoSidedCocycle_add`:
  autonomous skew-product lift $\mathcal{F}(x, \mathbf{u}) = (f(x, u_0), \sigma(\mathbf{u}))$,
  its restriction to strongly shift-invariant subsets, and two-sided cocycle extension for
  bijective fiber maps.

## Source correspondence

* `Transitions-in-echo-index.tex` (`arXiv:2309.04728`):
  - : input-driven system $x[k+1] = f(x[k], u[k])$ (`drivenStep`).
  - : nonautonomous system $x[k+1] = F(x[k], k)$ (`drivenStep`).
  - : two-sided dyadic shift metric (`dyadicSeriesSum`, `dyadicShiftDist`,
    `DyadicShiftSeq`, `shiftHomeomorph`, `homeomorphPi`, `IsStronglyShiftInvariant`,
    `orbitClosure`).
  - : autonomous skew-product lift (`skewMap`, `skewMapSubshift`).
  - : skew-product iteration, forward cocycle, cocycle law, and
    two-sided extension for invertible fiber maps (`cocycle`, `cocycle_add`, `skewMap_iterate`,
    `twoSidedCocycle`, `twoSidedCocycle_add`).
  - : iterated function system representation
    $x[k+1] = f_{u[k]}(x[k])$ (`fiberMap`, `drivenStep_eq_fiberMap`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped NNReal

namespace Papers.arxiv_2309_04728

open SymbolicDynamics.FullShift

/-! ### Two-sided dyadic series and tail bounds -/

section DyadicSeries

/-- Two-sided dyadic weighted sum $\sum_{k \in \mathbb{Z}} a_k / 2^{|k|}$. -/
def dyadicSeriesSum (a : ℤ → ℝ) : ℝ :=
  ∑' k : ℤ, a k / (2 : ℝ) ^ |k|

/-- Definitional expansion of `dyadicSeriesSum`. -/
theorem dyadicSeriesSum_def (a : ℤ → ℝ) :
    dyadicSeriesSum a = ∑' k : ℤ, a k / (2 : ℝ) ^ |k| := rfl

private lemma zpow_abs_int_eq_pow_natAbs (k : ℤ) :
    (2 : ℝ) ^ |k| = (2 : ℝ) ^ k.natAbs := by
  have hk : |k| = (k.natAbs : ℤ) := Int.abs_eq_natAbs k
  rw [hk, zpow_natCast]

private lemma summable_half_pow_nat : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
  summable_geometric_of_lt_one (by positivity) (by norm_num)

private lemma tsum_half_pow_nat : (∑' n : ℕ, (1 / 2 : ℝ) ^ n) = 2 := by
  rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]
  norm_num

private lemma one_div_dyadic_neg_succ (n : ℕ) :
    (1 : ℝ) / (2 : ℝ) ^ |-(n + 1 : ℤ)| = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
  have habs : |-(n + 1 : ℤ)| = ((n + 1 : ℕ) : ℤ) := by
    rw [abs_neg, ← Nat.cast_add_one, Int.abs_natCast]
  rw [habs, zpow_natCast, pow_succ', one_div_pow]
  ring

private lemma summable_dyadic_neg_succ :
    Summable (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ |-(n + 1 : ℤ)|) := by
  have hfn : (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ |-(n + 1 : ℤ)|) =
      fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n :=
    funext one_div_dyadic_neg_succ
  rw [hfn]
  exact summable_half_pow_nat.mul_left (1 / 2 : ℝ)

/-- The constant-one two-sided dyadic series $\sum_{k \in \mathbb{Z}} 2^{-|k|}$ is summable. -/
theorem summable_dyadicSeries_one : Summable (fun k : ℤ ↦ (1 : ℝ) / (2 : ℝ) ^ |k|) := by
  refine Summable.of_nat_of_neg_add_one ?_ summable_dyadic_neg_succ
  simpa [zpow_abs_int_eq_pow_natAbs, one_div_pow] using summable_half_pow_nat

/-- Exact evaluation $\sum_{k \in \mathbb{Z}} 2^{-|k|} = 3$. -/
theorem dyadicSeriesSum_one : dyadicSeriesSum (fun _ ↦ 1) = 3 := by
  rw [dyadicSeriesSum_def, tsum_of_nat_of_neg_add_one]
  · have hpos : (∑' n : ℕ, (1 : ℝ) / (2 : ℝ) ^ |(n : ℤ)|) = 2 := by
      simpa [zpow_abs_int_eq_pow_natAbs, one_div_pow] using tsum_half_pow_nat
    have hneg : (∑' n : ℕ, (1 : ℝ) / (2 : ℝ) ^ |-(n + 1 : ℤ)|) = 1 := by
      simp_rw [one_div_dyadic_neg_succ, tsum_mul_left, tsum_half_pow_nat]
      norm_num
    rw [hpos, hneg]
    norm_num
  · simpa [zpow_abs_int_eq_pow_natAbs, one_div_pow] using summable_half_pow_nat
  · exact summable_dyadic_neg_succ

/-- Tail bound $\sum_{|k| > N} 2^{-|k|} \le 2 / 2^N$ for all $N \in \mathbb{N}$. -/
theorem dyadicSeries_tail_le (N : ℕ) :
    (∑' k : {k : ℤ // (N : ℤ) < |k|}, (1 : ℝ) / (2 : ℝ) ^ |k.1|) ≤ 2 / (2 : ℝ) ^ N := by
  let S : Set ℤ := {k : ℤ | (N : ℤ) < |k|}
  let T : Set ℕ := {n : ℕ | N + 1 ≤ n}
  have hsub : (∑' k : {k : ℤ // (N : ℤ) < |k|}, (1 : ℝ) / (2 : ℝ) ^ |k.1|) =
      ∑' k : ℤ, S.indicator (fun z : ℤ ↦ (1 : ℝ) / (2 : ℝ) ^ |z|) k :=
    tsum_subtype S (fun z : ℤ ↦ (1 : ℝ) / (2 : ℝ) ^ |z|)
  have hsum_ind : Summable (S.indicator (fun z : ℤ ↦ (1 : ℝ) / (2 : ℝ) ^ |z|)) :=
    summable_dyadicSeries_one.indicator S
  have hsum_nat : Summable (fun n : ℕ ↦ S.indicator (fun z : ℤ ↦ (1 : ℝ) / (2 : ℝ) ^ |z|) n) :=
    hsum_ind.comp_injective Nat.cast_injective
  have hsum_neg : Summable (fun n : ℕ ↦
      S.indicator (fun z : ℤ ↦ (1 : ℝ) / (2 : ℝ) ^ |z|) (-(n + 1 : ℤ))) :=
    hsum_ind.comp_injective fun a b h ↦ by omega
  have hsum_T : Summable (T.indicator (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n)) :=
    summable_half_pow_nat.indicator T
  have hT_eq : (∑' n : ℕ, T.indicator (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) n) =
      ∑' m : ℕ, (1 / 2 : ℝ) ^ (N + 1 + m) := by
    rw [← tsum_subtype T (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n)]
    let e : ℕ ≃ {n : ℕ // N + 1 ≤ n} :=
      { toFun := fun m ↦ ⟨N + 1 + m, by omega⟩
        invFun := fun x ↦ x.1 - (N + 1)
        left_inv := fun m ↦ by dsimp; omega
        right_inv := fun x ↦ Subtype.ext (by dsimp; have := x.2; omega) }
    exact (e.tsum_eq fun x : {n : ℕ // N + 1 ≤ n} ↦ (1 / 2 : ℝ) ^ x.1).symm
  have hpos_le : (∑' n : ℕ, S.indicator (fun z : ℤ ↦ (1 : ℝ) / (2 : ℝ) ^ |z|) n) ≤
      ∑' m : ℕ, (1 / 2 : ℝ) ^ (N + 1 + m) := by
    rw [← hT_eq]
    refine hsum_nat.tsum_le_tsum (fun n ↦ ?_) hsum_T
    by_cases hn : N + 1 ≤ n
    · have hS : (n : ℤ) ∈ S := by
        change (N : ℤ) < |(n : ℤ)|
        rw [Int.abs_natCast]
        omega
      have hT : n ∈ T := hn
      rw [Set.indicator_of_mem hS, Set.indicator_of_mem hT, Int.abs_natCast, zpow_natCast,
        one_div_pow]
    · have hS : (n : ℤ) ∉ S := by
        change ¬ ((N : ℤ) < |(n : ℤ)|)
        rw [Int.abs_natCast]
        omega
      have hT : n ∉ T := hn
      rw [Set.indicator_of_notMem hS, Set.indicator_of_notMem hT]
  have hneg_le : (∑' n : ℕ, S.indicator (fun z : ℤ ↦ (1 : ℝ) / (2 : ℝ) ^ |z|) (-(n + 1 : ℤ))) ≤
      ∑' m : ℕ, (1 / 2 : ℝ) ^ (N + 1 + m) := by
    let T' : Set ℕ := {n : ℕ | N ≤ n}
    have hsum_T' : Summable (T'.indicator (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1))) :=
      (summable_half_pow_nat.comp_injective Nat.succ_injective).indicator T'
    have hT'_eq : (∑' n : ℕ, T'.indicator (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) n) =
        ∑' m : ℕ, (1 / 2 : ℝ) ^ (N + 1 + m) := by
      rw [← tsum_subtype T' (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1))]
      let e : ℕ ≃ ↑T' :=
        { toFun := fun m ↦ ⟨N + m, by change N ≤ N + m; omega⟩
          invFun := fun x ↦ x.1 - N
          left_inv := fun m ↦ by dsimp; omega
          right_inv := fun x ↦ Subtype.ext (by dsimp; have := x.2; change N ≤ x.1 at this; omega) }
      rw [← e.tsum_eq]
      congr 1
      ext m
      dsimp [e]
      congr 1
      omega
    rw [← hT'_eq]
    refine hsum_neg.tsum_le_tsum (fun n ↦ ?_) hsum_T'
    have habs : |-(n + 1 : ℤ)| = ((n + 1 : ℕ) : ℤ) := by
      rw [abs_neg, ← Nat.cast_add_one, Int.abs_natCast]
    by_cases hn : N ≤ n
    · have hS : -(n + 1 : ℤ) ∈ S := by
        change (N : ℤ) < |-(n + 1 : ℤ)|
        rw [habs]
        exact_mod_cast (by omega : N < n + 1)
      have hT : n ∈ T' := hn
      rw [Set.indicator_of_mem hS, Set.indicator_of_mem hT, habs, zpow_natCast, ← one_div_pow]
    · have hS : -(n + 1 : ℤ) ∉ S := by
        change ¬ ((N : ℤ) < |-(n + 1 : ℤ)|)
        rw [habs]
        exact_mod_cast Nat.not_lt.mpr (by omega : n + 1 ≤ N)
      have hT : n ∉ T' := hn
      rw [Set.indicator_of_notMem hS, Set.indicator_of_notMem hT]
  have htail : (∑' m : ℕ, (1 / 2 : ℝ) ^ (N + 1 + m)) = 1 / (2 : ℝ) ^ N := by
    have h1 : ∀ m : ℕ, (1 / 2 : ℝ) ^ (N + 1 + m) = (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ m :=
      fun m ↦ pow_add _ _ _
    simp_rw [h1, tsum_mul_left, tsum_half_pow_nat]
    rw [pow_succ', one_div_pow]
    ring
  rw [hsub, tsum_of_nat_of_neg_add_one hsum_nat hsum_neg]
  have htwo : (2 : ℝ) / (2 : ℝ) ^ N = 1 / (2 : ℝ) ^ N + 1 / (2 : ℝ) ^ N := by ring
  linarith

end DyadicSeries

/-! ### Two-sided dyadic shift metric and product topology equivalence -/

section DyadicMetric

/-- Two-sided dyadic shift distance
$d(\mathbf{u}, \mathbf{v}) = \sum_{k \in \mathbb{Z}} d_U(u_k, v_k) / 2^{|k|}$. -/
def dyadicShiftDist {U : Type*} [Dist U] (u v : ℤ → U) : ℝ :=
  ∑' k : ℤ, dist (u k) (v k) / (2 : ℝ) ^ |k|

/-- Definitional expansion of `dyadicShiftDist`. -/
theorem dyadicShiftDist_def {U : Type*} [Dist U] (u v : ℤ → U) :
    dyadicShiftDist u v = ∑' k : ℤ, dist (u k) (v k) / (2 : ℝ) ^ |k| := rfl

private lemma exists_dist_bound (U : Type*) [PseudoMetricSpace U] [BoundedSpace U] :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x y : U, dist x y ≤ D := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp (Bornology.isBounded_univ.mpr ‹BoundedSpace U›)
  exact ⟨max C 0, le_max_right _ _, fun x y ↦ (hC trivial trivial).trans (le_max_left _ _)⟩

/-- The series defining `dyadicShiftDist u v` is summable when `U` is a bounded pseudo-metric
space. -/
theorem summable_dyadicShiftDist {U : Type*} [PseudoMetricSpace U] [BoundedSpace U]
    (u v : ℤ → U) :
    Summable (fun k : ℤ ↦ dist (u k) (v k) / (2 : ℝ) ^ |k|) := by
  obtain ⟨D, -, hD⟩ := exists_dist_bound U
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
    (summable_dyadicSeries_one.mul_left D)
  rw [mul_one_div]
  exact div_le_div_of_nonneg_right (hD (u k) (v k)) (by positivity)

/-- `dyadicShiftDist` vanishes on identical sequences. -/
theorem dyadicShiftDist_self {U : Type*} [PseudoMetricSpace U] (u : ℤ → U) :
    dyadicShiftDist u u = 0 := by
  simp [dyadicShiftDist]

/-- `dyadicShiftDist` is symmetric. -/
theorem dyadicShiftDist_comm {U : Type*} [PseudoMetricSpace U] (u v : ℤ → U) :
    dyadicShiftDist u v = dyadicShiftDist v u := by
  rw [dyadicShiftDist_def, dyadicShiftDist_def]
  congr 1 with k
  rw [dist_comm]

/-- `dyadicShiftDist` is non-negative. -/
theorem dyadicShiftDist_nonneg {U : Type*} [PseudoMetricSpace U] (u v : ℤ → U) :
    0 ≤ dyadicShiftDist u v :=
  tsum_nonneg fun _ ↦ by positivity

/-- Triangle inequality for `dyadicShiftDist` on a bounded pseudo-metric space. -/
theorem dyadicShiftDist_triangle {U : Type*} [PseudoMetricSpace U] [BoundedSpace U]
    (u v w : ℤ → U) :
    dyadicShiftDist u w ≤ dyadicShiftDist u v + dyadicShiftDist v w := by
  rw [dyadicShiftDist_def, dyadicShiftDist_def, dyadicShiftDist_def,
    ← (summable_dyadicShiftDist u v).tsum_add (summable_dyadicShiftDist v w)]
  refine (summable_dyadicShiftDist u w).tsum_le_tsum (fun k ↦ ?_)
    ((summable_dyadicShiftDist u v).add (summable_dyadicShiftDist v w))
  rw [← add_div]
  exact div_le_div_of_nonneg_right (dist_triangle (u k) (v k) (w k)) (by positivity)

/-- Coordinatewise bound `dist (u k) (v k) / 2^{|k|} ≤ dyadicShiftDist u v`. -/
theorem dist_apply_div_le_dyadicShiftDist {U : Type*} [PseudoMetricSpace U]
    [BoundedSpace U] (u v : ℤ → U) (k : ℤ) :
    dist (u k) (v k) / (2 : ℝ) ^ |k| ≤ dyadicShiftDist u v :=
  (summable_dyadicShiftDist u v).le_tsum k fun _ _ ↦ by positivity

/-- Definiteness of `dyadicShiftDist` on a bounded metric space. -/
theorem eq_of_dyadicShiftDist_eq_zero {U : Type*} [MetricSpace U] [BoundedSpace U]
    {u v : ℤ → U} (h : dyadicShiftDist u v = 0) : u = v := by
  funext k
  have hk : dist (u k) (v k) / (2 : ℝ) ^ |k| = 0 :=
    le_antisymm ((dist_apply_div_le_dyadicShiftDist u v k).trans_eq h) (by positivity)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ |k| := by positivity
  rw [div_eq_zero_iff] at hk
  exact dist_eq_zero.mp (hk.resolve_right hpos.ne')

private lemma dyadicShiftDist_shift_int_le {U : Type*} [PseudoMetricSpace U]
    [BoundedSpace U] (m : ℤ) (u v : ℤ → U) :
    dyadicShiftDist (shift m u) (shift m v) ≤ (2 : ℝ) ^ |m| * dyadicShiftDist u v := by
  rw [dyadicShiftDist_def, dyadicShiftDist_def, ← tsum_mul_left]
  rw [((Equiv.addLeft m).tsum_eq
    fun k ↦ (2 : ℝ) ^ |m| * (dist (u k) (v k) / (2 : ℝ) ^ |k|)).symm]
  refine (summable_dyadicShiftDist (shift m u) (shift m v)).tsum_le_tsum (fun k ↦ ?_) ?_
  · simp only [shift_apply]
    have habs : |m + k| ≤ |m| + |k| := abs_add_le m k
    have hpow : (2 : ℝ) ^ |m + k| ≤ (2 : ℝ) ^ (|m| + |k|) :=
      zpow_le_zpow_right₀ (by norm_num) habs
    have hsplit : (2 : ℝ) ^ (|m| + |k|) = (2 : ℝ) ^ |m| * (2 : ℝ) ^ |k| :=
      zpow_add₀ (by norm_num) |m| |k|
    calc
      dist (u (m + k)) (v (m + k)) / (2 : ℝ) ^ |k|
          = (2 : ℝ) ^ |m| * (dist (u (m + k)) (v (m + k)) / ((2 : ℝ) ^ |m| * (2 : ℝ) ^ |k|)) := by
            have hm : (2 : ℝ) ^ |m| ≠ 0 := by positivity
            field_simp [hm]
      _ ≤ (2 : ℝ) ^ |m| * (dist (u (m + k)) (v (m + k)) / (2 : ℝ) ^ |m + k|) := by
          gcongr
          rw [← hsplit]
          exact hpow
  · exact ((Equiv.addLeft m).summable_iff.mpr (summable_dyadicShiftDist u v)).mul_left _

/-- Forward unit shift is Lipschitz with constant `2` under `dyadicShiftDist`. -/
theorem dyadicShiftDist_shift_one_le {U : Type*} [PseudoMetricSpace U] [BoundedSpace U]
    (u v : ℤ → U) :
    dyadicShiftDist (shift (1 : ℤ) u) (shift (1 : ℤ) v) ≤ 2 * dyadicShiftDist u v := by
  simpa using dyadicShiftDist_shift_int_le (1 : ℤ) u v

/-- Backward unit shift is Lipschitz with constant `2` under `dyadicShiftDist`. -/
theorem dyadicShiftDist_shift_neg_one_le {U : Type*} [PseudoMetricSpace U]
    [BoundedSpace U] (u v : ℤ → U) :
    dyadicShiftDist (shift (-1 : ℤ) u) (shift (-1 : ℤ) v) ≤ 2 * dyadicShiftDist u v := by
  simpa using dyadicShiftDist_shift_int_le (-1 : ℤ) u v

/-- Type synonym for bi-infinite sequences `ℤ → U` endowed with the two-sided dyadic shift
metric `dyadicShiftDist`. -/
@[ext]
structure DyadicShiftSeq (U : Type*) where
  /-- Underlying bi-infinite sequence `ℤ → U`. -/
  toSeq : ℤ → U

/-- Construct an element of `DyadicShiftSeq U` from a bi-infinite sequence `ℤ → U`. -/
def DyadicShiftSeq.ofSeq {U : Type*} (u : ℤ → U) : DyadicShiftSeq U :=
  ⟨u⟩

/-- Definitional expansion of `DyadicShiftSeq.ofSeq`. -/
theorem DyadicShiftSeq.ofSeq_def {U : Type*} (u : ℤ → U) :
    DyadicShiftSeq.ofSeq u = ⟨u⟩ := rfl

@[simp, grind =]
theorem DyadicShiftSeq.toSeq_ofSeq {U : Type*} (u : ℤ → U) :
    (DyadicShiftSeq.ofSeq u).toSeq = u := rfl

@[simp, grind =]
theorem DyadicShiftSeq.ofSeq_toSeq {U : Type*} (u : DyadicShiftSeq U) :
    DyadicShiftSeq.ofSeq u.toSeq = u := rfl

/-- `DyadicShiftSeq.toSeq` is injective. -/
theorem DyadicShiftSeq.toSeq_injective {U : Type*} :
    Function.Injective (DyadicShiftSeq.toSeq (U := U)) :=
  fun _ _ h ↦ DyadicShiftSeq.ext h

/-- `DyadicShiftSeq.ofSeq` is injective. -/
theorem DyadicShiftSeq.ofSeq_injective {U : Type*} :
    Function.Injective (DyadicShiftSeq.ofSeq (U := U)) :=
  fun _ _ h ↦ congrArg DyadicShiftSeq.toSeq h

/-- Canonical bijection between `DyadicShiftSeq U` and `ℤ → U`. -/
def DyadicShiftSeq.equivSeq (U : Type*) : DyadicShiftSeq U ≃ (ℤ → U) where
  toFun := DyadicShiftSeq.toSeq
  invFun := DyadicShiftSeq.ofSeq
  left_inv := DyadicShiftSeq.ofSeq_toSeq
  right_inv := DyadicShiftSeq.toSeq_ofSeq

@[simp, grind =]
theorem DyadicShiftSeq.equivSeq_apply {U : Type*} (u : DyadicShiftSeq U) :
    DyadicShiftSeq.equivSeq U u = u.toSeq := rfl

@[simp, grind =]
theorem DyadicShiftSeq.equivSeq_symm_apply {U : Type*} (u : ℤ → U) :
    (DyadicShiftSeq.equivSeq U).symm u = DyadicShiftSeq.ofSeq u := rfl

/-- Metric space structure on `DyadicShiftSeq U` induced by `dyadicShiftDist`. -/
instance instMetricSpaceDyadicShiftSeq {U : Type*} [MetricSpace U] [BoundedSpace U] :
    MetricSpace (DyadicShiftSeq U) where
  dist u v := dyadicShiftDist u.toSeq v.toSeq
  dist_self u := dyadicShiftDist_self u.toSeq
  dist_comm u v := dyadicShiftDist_comm u.toSeq v.toSeq
  dist_triangle u v w := dyadicShiftDist_triangle u.toSeq v.toSeq w.toSeq
  eq_of_dist_eq_zero h := DyadicShiftSeq.ext (eq_of_dyadicShiftDist_eq_zero h)

@[simp, grind =]
theorem dist_dyadicShiftSeq {U : Type*} [MetricSpace U] [BoundedSpace U]
    (u v : DyadicShiftSeq U) :
    dist u v = dyadicShiftDist u.toSeq v.toSeq := rfl

/-- The two-sided unit shift acts as a homeomorphism on `DyadicShiftSeq U`. -/
def shiftHomeomorph {U : Type*} [MetricSpace U] [BoundedSpace U] :
    DyadicShiftSeq U ≃ₜ DyadicShiftSeq U where
  toFun u := DyadicShiftSeq.ofSeq (shift (1 : ℤ) u.toSeq)
  invFun u := DyadicShiftSeq.ofSeq (shift (-1 : ℤ) u.toSeq)
  left_inv u := by
    apply DyadicShiftSeq.ext
    simp [← shift_add]
  right_inv u := by
    apply DyadicShiftSeq.ext
    simp [← shift_add]
  continuous_toFun :=
    (LipschitzWith.of_dist_le_mul (K := 2) fun u v ↦ by
      simpa using dyadicShiftDist_shift_one_le u.toSeq v.toSeq).continuous
  continuous_invFun :=
    (LipschitzWith.of_dist_le_mul (K := 2) fun u v ↦ by
      simpa using dyadicShiftDist_shift_neg_one_le u.toSeq v.toSeq).continuous

@[simp, grind =]
theorem shiftHomeomorph_apply {U : Type*} [MetricSpace U] [BoundedSpace U]
    (u : DyadicShiftSeq U) :
    shiftHomeomorph u = DyadicShiftSeq.ofSeq (shift (1 : ℤ) u.toSeq) := rfl

@[simp, grind =]
theorem shiftHomeomorph_symm_apply {U : Type*} [MetricSpace U] [BoundedSpace U]
    (u : DyadicShiftSeq U) :
    shiftHomeomorph.symm u = DyadicShiftSeq.ofSeq (shift (-1 : ℤ) u.toSeq) := rfl

/-- Continuity of the canonical projection `DyadicShiftSeq.toSeq` into the product topology. -/
theorem continuous_toSeq {U : Type*} [MetricSpace U] [BoundedSpace U] :
    Continuous (DyadicShiftSeq.toSeq (U := U)) := by
  refine continuous_pi fun k ↦ Metric.continuous_iff.mpr fun u ε hε ↦ ?_
  have hpow : (0 : ℝ) < (2 : ℝ) ^ |k| := by positivity
  refine ⟨ε / (2 : ℝ) ^ |k|, div_pos hε hpow, fun v hv ↦ ?_⟩
  have hle : dist (v.toSeq k) (u.toSeq k) / (2 : ℝ) ^ |k| < ε / (2 : ℝ) ^ |k| :=
    (dist_apply_div_le_dyadicShiftDist v.toSeq u.toSeq k).trans_lt hv
  exact (div_lt_div_iff_of_pos_right hpow).mp hle

/-- Continuity of `DyadicShiftSeq.ofSeq` from the product topology to the dyadic metric. -/
theorem continuous_ofSeq {U : Type*} [MetricSpace U] [BoundedSpace U] :
    Continuous (DyadicShiftSeq.ofSeq (U := U)) := by
  refine continuous_iff_continuousAt.mpr fun u ↦
    Metric.nhds_basis_ball.tendsto_right_iff.mpr fun ε hε ↦ ?_
  obtain ⟨D, hD0, hD⟩ := exists_dist_bound U
  by_cases hDzero : D = 0
  · refine Filter.mem_of_superset univ_mem fun v _ ↦ ?_
    change DyadicShiftSeq.ofSeq v ∈ Metric.ball (DyadicShiftSeq.ofSeq u) ε
    rw [Metric.mem_ball, dist_dyadicShiftSeq,
      DyadicShiftSeq.toSeq_ofSeq, DyadicShiftSeq.toSeq_ofSeq]
    have h0 : dyadicShiftDist v u = 0 := by
      refine le_antisymm ?_ (dyadicShiftDist_nonneg v u)
      calc
        dyadicShiftDist v u ≤ D * dyadicSeriesSum (fun _ ↦ 1) := by
          rw [dyadicShiftDist_def, dyadicSeriesSum_def, ← tsum_mul_left]
          refine (summable_dyadicShiftDist v u).tsum_le_tsum (fun k ↦ ?_)
            (summable_dyadicSeries_one.mul_left D)
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right (hD (v k) (u k)) (by positivity)
        _ = 0 := by simp [hDzero]
    simpa [h0] using hε
  · have hDpos : 0 < D := lt_of_le_of_ne hD0 (Ne.symm hDzero)
    have htend : Tendsto (fun N : ℕ ↦ D * (2 * (1 / 2 : ℝ) ^ N)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 2 |>.const_mul D
    obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.mp htend (ε / 2) (half_pos hε)).exists
    let I : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
    let δ : ℝ := ε / (2 * ((I.card : ℝ) + 1))
    have hδ : 0 < δ := by positivity
    let s : Set (ℤ → U) := Set.pi (I : Set ℤ) fun k ↦ Metric.ball (u k) δ
    refine Filter.mem_of_superset (isOpen_set_pi I.finite_toSet (fun _ _ ↦ Metric.isOpen_ball)
      |>.mem_nhds (fun k _ ↦ Metric.mem_ball_self hδ)) fun v hv ↦ ?_
    change DyadicShiftSeq.ofSeq v ∈ Metric.ball (DyadicShiftSeq.ofSeq u) ε
    rw [Metric.mem_ball, dist_dyadicShiftSeq,
      DyadicShiftSeq.toSeq_ofSeq, DyadicShiftSeq.toSeq_ofSeq,
      dyadicShiftDist_def, ← (summable_dyadicShiftDist v u).sum_add_tsum_compl (s := I)]
    have hfin : (∑ k ∈ I, dist (v k) (u k) / (2 : ℝ) ^ |k|) < ε / 2 := by
      have hterm : ∀ k ∈ I, dist (v k) (u k) / (2 : ℝ) ^ |k| ≤ δ := fun k hk ↦ by
        have hkball : dist (v k) (u k) < δ := hv k hk
        have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ |k| := by
          rw [zpow_abs_int_eq_pow_natAbs]
          exact one_le_pow₀ (by norm_num)
        exact (div_le_self dist_nonneg hpow1).trans hkball.le
      calc
        (∑ k ∈ I, dist (v k) (u k) / (2 : ℝ) ^ |k|) ≤ ∑ _k ∈ I, δ := Finset.sum_le_sum hterm
        _ = (I.card : ℝ) * δ := by simp
        _ < ε / 2 := by
          dsimp [δ]
          have hden : 0 < 2 * ((I.card : ℝ) + 1) := by positivity
          rw [mul_div_assoc', div_lt_div_iff₀ hden two_pos]
          nlinarith
    have htail_eq : (∑' k : ↑(I : Set ℤ)ᶜ, dist (v k.1) (u k.1) / (2 : ℝ) ^ |k.1|) =
        ∑' k : {k : ℤ // (N : ℤ) < |k|}, dist (v k.1) (u k.1) / (2 : ℝ) ^ |k.1| := by
      let e : ↑(I : Set ℤ)ᶜ ≃ {k : ℤ // (N : ℤ) < |k|} :=
        Equiv.subtypeEquivRight fun k ↦ by
          simp only [I, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_Icc,
            not_and_or, not_le, lt_abs]
          omega
      exact e.tsum_eq fun k ↦ dist (v k.1) (u k.1) / (2 : ℝ) ^ |k.1|
    have htail : (∑' k : ↑(I : Set ℤ)ᶜ, dist (v k.1) (u k.1) / (2 : ℝ) ^ |k.1|) <
        ε / 2 := by
      rw [htail_eq]
      have hsumm : Summable (fun k : {k : ℤ // (N : ℤ) < |k|} ↦
          (1 : ℝ) / (2 : ℝ) ^ |k.1|) :=
        summable_dyadicSeries_one.subtype _
      calc
        (∑' k : {k : ℤ // (N : ℤ) < |k|}, dist (v k.1) (u k.1) / (2 : ℝ) ^ |k.1|)
            ≤ ∑' k : {k : ℤ // (N : ℤ) < |k|}, D * ((1 : ℝ) / (2 : ℝ) ^ |k.1|) := by
              refine ((summable_dyadicShiftDist v u).subtype _).tsum_le_tsum (fun k ↦ ?_)
                (hsumm.mul_left D)
              rw [mul_one_div]
              exact div_le_div_of_nonneg_right (hD (v k.1) (u k.1)) (by positivity)
        _ = D * ∑' k : {k : ℤ // (N : ℤ) < |k|}, (1 : ℝ) / (2 : ℝ) ^ |k.1| := tsum_mul_left
        _ ≤ D * (2 / (2 : ℝ) ^ N) := mul_le_mul_of_nonneg_left (dyadicSeries_tail_le N) hD0
        _ < ε / 2 := by
          have hN' : |D * (2 * (1 / 2 : ℝ) ^ N) - 0| < ε / 2 := by
            simpa [Real.dist_eq] using hN
          rw [sub_zero, abs_of_nonneg (by positivity), one_div_pow] at hN'
          simpa [div_eq_mul_inv] using hN'
    linarith

/-- The dyadic shift metric induces the Tychonoff product topology on `ℤ → U` whenever `U` is a
bounded metric space. -/
def homeomorphPi {U : Type*} [MetricSpace U] [BoundedSpace U] :
    DyadicShiftSeq U ≃ₜ (ℤ → U) where
  toEquiv := DyadicShiftSeq.equivSeq U
  continuous_toFun := continuous_toSeq
  continuous_invFun := continuous_ofSeq

@[simp, grind =]
theorem homeomorphPi_apply {U : Type*} [MetricSpace U] [BoundedSpace U]
    (u : DyadicShiftSeq U) :
    homeomorphPi u = u.toSeq := rfl

@[simp, grind =]
theorem homeomorphPi_symm_apply {U : Type*} [MetricSpace U] [BoundedSpace U]
    (u : ℤ → U) :
    homeomorphPi.symm u = DyadicShiftSeq.ofSeq u := rfl

end DyadicMetric

/-! ### Strong shift invariance and two-sided orbit closure -/

section ShiftInvariance

/-- A subset `𝒱 ⊆ (ℤ → U)` is strongly shift-invariant if `shift 1 '' 𝒱 = 𝒱`. -/
def IsStronglyShiftInvariant {U : Type*} (𝒱 : Set (ℤ → U)) : Prop :=
  shift (1 : ℤ) '' 𝒱 = 𝒱

/-- Definitional expansion of `IsStronglyShiftInvariant`. -/
theorem isStronglyShiftInvariant_def {U : Type*} (𝒱 : Set (ℤ → U)) :
    IsStronglyShiftInvariant 𝒱 = (shift (1 : ℤ) '' 𝒱 = 𝒱) := rfl

@[simp, grind =]
theorem isStronglyShiftInvariant_iff {U : Type*} {𝒱 : Set (ℤ → U)} :
    IsStronglyShiftInvariant 𝒱 ↔ shift (1 : ℤ) '' 𝒱 = 𝒱 := Iff.rfl

private lemma shift_neg_one_image_eq {U : Type*} {𝒱 : Set (ℤ → U)}
    (h : IsStronglyShiftInvariant 𝒱) : shift (-1 : ℤ) '' 𝒱 = 𝒱 := by
  calc
    shift (-1 : ℤ) '' 𝒱 = shift (-1 : ℤ) '' (shift (1 : ℤ) '' 𝒱) := by rw [h]
    _ = (fun u ↦ shift (-1 : ℤ) (shift (1 : ℤ) u)) '' 𝒱 := by
      rw [Set.image_image]
    _ = 𝒱 := by
      have hid : (fun u : ℤ → U ↦ shift (-1 : ℤ) (shift (1 : ℤ) u)) = id := by
        ext u k
        simp [shift_apply]
      rw [hid, Set.image_id]

/-- Every integer shift maps a strongly shift-invariant set onto itself. -/
theorem IsStronglyShiftInvariant.image_shift_int_eq {U : Type*} {𝒱 : Set (ℤ → U)}
    (h : IsStronglyShiftInvariant 𝒱) (k : ℤ) :
    shift k '' 𝒱 = 𝒱 := by
  have hnat : ∀ n : ℕ, shift (n : ℤ) '' 𝒱 = 𝒱 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hcomp : (shift ((n + 1 : ℕ) : ℤ) : (ℤ → U) → ℤ → U) =
          fun u ↦ shift (1 : ℤ) (shift (n : ℤ) u) := by
        ext u m
        simp only [shift_apply]
        congr 1
        omega
      rw [hcomp, ← Set.image_image, ih, h]
  have hneg : ∀ n : ℕ, shift (-(n : ℤ)) '' 𝒱 = 𝒱 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hcomp : (shift (-((n + 1 : ℕ) : ℤ)) : (ℤ → U) → ℤ → U) =
          fun u ↦ shift (-1 : ℤ) (shift (-(n : ℤ)) u) := by
        ext u m
        simp only [shift_apply]
        congr 1
        omega
      rw [hcomp, ← Set.image_image, ih, shift_neg_one_image_eq h]
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · exact hnat n
  · exact hneg n

/-- A strongly shift-invariant set is mapped into itself by every integer shift. -/
theorem IsStronglyShiftInvariant.mapsTo {U : Type*} {𝒱 : Set (ℤ → U)}
    (h : IsStronglyShiftInvariant 𝒱) (k : ℤ) :
    Set.MapsTo (shift k) 𝒱 𝒱 := by
  intro u hu
  rw [← h.image_shift_int_eq k]
  exact Set.mem_image_of_mem _ hu

/-- Two-sided orbit closure
$\mathcal{U}(\mathbf{u}) = \overline{\{\sigma^k(\mathbf{u}) : k \in \mathbb{Z}\}}$
viewed as a subshift in `Subshift U ℤ`. -/
def orbitClosure {U : Type*} [TopologicalSpace U] (u : ℤ → U) : Subshift U ℤ :=
  Subshift.hull {u}

/-- Definitional expansion of `orbitClosure`. -/
theorem orbitClosure_def {U : Type*} [TopologicalSpace U] (u : ℤ → U) :
    orbitClosure u = Subshift.hull {u} := rfl

@[simp, norm_cast]
theorem coe_orbitClosure {U : Type*} [TopologicalSpace U] (u : ℤ → U) :
    ((orbitClosure u : Subshift U ℤ) : Set (ℤ → U)) = closure (⋃ k : ℤ, shift k '' {u}) := rfl

@[simp, grind =]
theorem mem_orbitClosure_iff {U : Type*} [TopologicalSpace U] {u v : ℤ → U} :
    v ∈ orbitClosure u ↔ v ∈ closure (⋃ k : ℤ, shift k '' {u}) := Iff.rfl

/-- Every two-sided shift translate of `u` belongs to `orbitClosure u`. -/
theorem shift_mem_orbitClosure {U : Type*} [TopologicalSpace U] (u : ℤ → U) (k : ℤ) :
    shift k u ∈ orbitClosure u :=
  subset_closure (Set.mem_iUnion.mpr ⟨k, Set.mem_image_of_mem _ rfl⟩)

/-- The orbit closure `orbitClosure u` is strongly shift-invariant. -/
theorem isStronglyShiftInvariant_orbitClosure {U : Type*} [TopologicalSpace U] (u : ℤ → U) :
    IsStronglyShiftInvariant (orbitClosure u : Set (ℤ → U)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨v, hv, rfl⟩
    exact (orbitClosure u).mapsTo (1 : ℤ) hv
  · intro v hv
    refine ⟨shift (-1 : ℤ) v, (orbitClosure u).mapsTo (-1 : ℤ) hv, ?_⟩
    simp [← shift_add]

end ShiftInvariance

/-! ### Input-driven dynamics, autonomous skew-product lift, and cocycles -/

section SkewProductCocycle

/-- Autonomous fiber map $f_a(x) = f(x, a)$ associated with symbol $a \in U$. -/
def fiberMap {X U : Type*} (f : X → U → X) (a : U) (x : X) : X :=
  f x a

/-- Definitional expansion of `fiberMap`. -/
theorem fiberMap_def {X U : Type*} (f : X → U → X) (a : U) (x : X) :
    fiberMap f a x = f x a := rfl

@[simp, grind =]
theorem fiberMap_apply {X U : Type*} (f : X → U → X) (a : U) (x : X) :
    fiberMap f a x = f x a := rfl

/-- Time-dependent step $F(x, k) = f(x, u[k])$ driven by input sequence $\mathbf{u}$. -/
def drivenStep {X U : Type*} (f : X → U → X) (u : ℤ → U) (k : ℤ) (x : X) : X :=
  f x (u k)

/-- Definitional expansion of `drivenStep`. -/
theorem drivenStep_def {X U : Type*} (f : X → U → X) (u : ℤ → U) (k : ℤ) (x : X) :
    drivenStep f u k x = f x (u k) := rfl

@[simp, grind =]
theorem drivenStep_apply {X U : Type*} (f : X → U → X) (u : ℤ → U) (k : ℤ) (x : X) :
    drivenStep f u k x = f x (u k) := rfl

/-- Switching-system identity $F(x, k) = f_{u[k]}(x)$. -/
theorem drivenStep_eq_fiberMap {X U : Type*} (f : X → U → X) (u : ℤ → U) (k : ℤ) (x : X) :
    drivenStep f u k x = fiberMap f (u k) x := rfl

/-- Forward cocycle $\Phi_{n, \mathbf{u}}(x)$ of length $n \in \mathbb{N}$ driven by
$\mathbf{u}$. -/
def cocycle {X U : Type*} (f : X → U → X) : ℕ → (ℤ → U) → X → X
  | 0, _, x => x
  | n + 1, u, x => f (cocycle f n u x) (u (n : ℤ))

@[simp, grind =]
theorem cocycle_zero {X U : Type*} (f : X → U → X) (u : ℤ → U) (x : X) :
    cocycle f 0 u x = x := rfl

@[simp, grind =]
theorem cocycle_succ {X U : Type*} (f : X → U → X) (n : ℕ) (u : ℤ → U) (x : X) :
    cocycle f (n + 1) u x = f (cocycle f n u x) (u (n : ℤ)) := rfl

@[simp]
theorem cocycle_one {X U : Type*} (f : X → U → X) (u : ℤ → U) (x : X) :
    cocycle f 1 u x = f x (u 0) := rfl

/-- Cocycle law
$\Phi_{n+k, \mathbf{u}}(x) = \Phi_{n, \sigma^k(\mathbf{u})}(\Phi_{k, \mathbf{u}}(x))$. -/
theorem cocycle_add {X U : Type*} (f : X → U → X) (n k : ℕ) (u : ℤ → U) (x : X) :
    cocycle f (n + k) u x = cocycle f n (shift (k : ℤ) u) (cocycle f k u x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add, cocycle_succ, ih, cocycle_succ, shift_apply, Nat.cast_add, add_comm]

/-- Joint continuity of the forward cocycle $(u, x) \mapsto \Phi_{n, u}(x)$ when $f$ is jointly
continuous. -/
theorem continuous_cocycle {X U : Type*} [TopologicalSpace X] [TopologicalSpace U]
    {f : X → U → X} (hf : Continuous (Function.uncurry f)) (n : ℕ) :
    Continuous (fun p : (ℤ → U) × X ↦ cocycle f n p.1 p.2) := by
  induction n with
  | zero => exact continuous_snd
  | succ n ih =>
    exact hf.comp (ih.prodMk ((continuous_apply (n : ℤ)).comp continuous_fst))

/-- Continuity of the state transition map $x \mapsto \Phi_{n, u}(x)$ for fixed input $u$. -/
theorem continuous_cocycle_apply {X U : Type*} [TopologicalSpace X] [TopologicalSpace U]
    {f : X → U → X} (hf : Continuous (Function.uncurry f)) (n : ℕ) (u : ℤ → U) :
    Continuous (cocycle f n u) :=
  (continuous_cocycle hf n).comp (continuous_const.prodMk continuous_id)

/-- Autonomous skew-product map $\mathcal{F}(x, \mathbf{u}) = (f(x, u[0]), \sigma(\mathbf{u}))$ on
$X \times U^{\mathbb{Z}}$. -/
def skewMap {X U : Type*} (f : X → U → X) (p : X × (ℤ → U)) : X × (ℤ → U) :=
  (f p.1 (p.2 0), shift (1 : ℤ) p.2)

/-- Definitional expansion of `skewMap`. -/
theorem skewMap_def {X U : Type*} (f : X → U → X) (p : X × (ℤ → U)) :
    skewMap f p = (f p.1 (p.2 0), shift (1 : ℤ) p.2) := rfl

@[simp, grind =]
theorem skewMap_apply {X U : Type*} (f : X → U → X) (x : X) (u : ℤ → U) :
    skewMap f (x, u) = (f x (u 0), shift (1 : ℤ) u) := rfl

/-- The autonomous skew-product map `skewMap f` is continuous when `f` is jointly continuous. -/
theorem continuous_skewMap {X U : Type*} [TopologicalSpace X] [TopologicalSpace U]
    {f : X → U → X} (hf : Continuous (Function.uncurry f)) :
    Continuous (skewMap f) :=
  (hf.comp (continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd))).prodMk
    ((continuous_shift (1 : ℤ)).comp continuous_snd)

/-- Skew-product iteration formula
$\mathcal{F}^n(x, \mathbf{u}) = (\Phi_{n, \mathbf{u}}(x), \sigma^n(\mathbf{u}))$. -/
theorem skewMap_iterate {X U : Type*} (f : X → U → X) (n : ℕ) (x : X) (u : ℤ → U) :
    (skewMap f)^[n] (x, u) = (cocycle f n u x, shift (n : ℤ) u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, skewMap_apply, shift_apply, add_zero, cocycle_succ,
      ← shift_add, Nat.cast_add_one, add_comm]

/-- Restriction of the autonomous skew-product map to $X \times \mathcal{V}$ for a strongly
shift-invariant subset $\mathcal{V} \subseteq U^{\mathbb{Z}}$. -/
def skewMapSubshift {X U : Type*} (f : X → U → X) {𝒱 : Set (ℤ → U)}
    (h𝒱 : IsStronglyShiftInvariant 𝒱) (p : X × 𝒱) : X × 𝒱 :=
  (f p.1 (p.2.1 0), ⟨shift (1 : ℤ) p.2.1, h𝒱.mapsTo (1 : ℤ) p.2.2⟩)

/-- Definitional expansion of `skewMapSubshift`. -/
theorem skewMapSubshift_def {X U : Type*} (f : X → U → X) {𝒱 : Set (ℤ → U)}
    (h𝒱 : IsStronglyShiftInvariant 𝒱) (p : X × 𝒱) :
    skewMapSubshift f h𝒱 p =
      (f p.1 (p.2.1 0), ⟨shift (1 : ℤ) p.2.1, h𝒱.mapsTo (1 : ℤ) p.2.2⟩) := rfl

@[simp, grind =]
theorem fst_skewMapSubshift {X U : Type*} (f : X → U → X) {𝒱 : Set (ℤ → U)}
    (h𝒱 : IsStronglyShiftInvariant 𝒱) (p : X × 𝒱) :
    (skewMapSubshift f h𝒱 p).1 = f p.1 (p.2.1 0) := rfl

@[simp, grind =]
theorem coe_snd_skewMapSubshift {X U : Type*} (f : X → U → X) {𝒱 : Set (ℤ → U)}
    (h𝒱 : IsStronglyShiftInvariant 𝒱) (p : X × 𝒱) :
    ((skewMapSubshift f h𝒱 p).2 : ℤ → U) = shift (1 : ℤ) p.2.1 := rfl

/-- The restricted skew-product map `skewMapSubshift f h𝒱` is continuous when `f` is jointly
continuous. -/
theorem continuous_skewMapSubshift {X U : Type*} [TopologicalSpace X] [TopologicalSpace U]
    {f : X → U → X} (hf : Continuous (Function.uncurry f)) {𝒱 : Set (ℤ → U)}
    (h𝒱 : IsStronglyShiftInvariant 𝒱) :
    Continuous (skewMapSubshift f h𝒱) := by
  have hsub : Continuous (fun p : X × 𝒱 ↦ (p.1, p.2.1)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  refine ((continuous_fst.comp (continuous_skewMap hf)).comp hsub).prodMk ?_
  exact (((continuous_snd.comp (continuous_skewMap hf)).comp hsub).subtype_mk _)

/-- Iteration of the restricted skew-product map `skewMapSubshift`. -/
theorem skewMapSubshift_iterate {X U : Type*} (f : X → U → X) {𝒱 : Set (ℤ → U)}
    (h𝒱 : IsStronglyShiftInvariant 𝒱) (n : ℕ) (x : X) (u : 𝒱) :
    (skewMapSubshift f h𝒱)^[n] (x, u) =
      (cocycle f n u.1 x, ⟨shift (n : ℤ) u.1, h𝒱.mapsTo (n : ℤ) u.2⟩) := by
  induction n with
  | zero =>
    ext <;> simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    ext
    · simp [cocycle_succ]
    · simp only [coe_snd_skewMapSubshift, ← shift_add, Nat.cast_add_one]

/-- Forward cocycle packaged as a bijection on `X` when every fiber map $f_a$ is bijective. -/
def cocycleEquiv {X U : Type*} (f : X → U → X)
    (hf : ∀ a, Function.Bijective (fiberMap f a)) : ℕ → (ℤ → U) → X ≃ X
  | 0, _ => Equiv.refl X
  | n + 1, u =>
    (cocycleEquiv f hf n u).trans
      (Equiv.ofBijective (fiberMap f (u (n : ℤ))) (hf (u (n : ℤ))))

@[simp]
theorem cocycleEquiv_apply {X U : Type*} (f : X → U → X)
    (hf : ∀ a, Function.Bijective (fiberMap f a)) (n : ℕ) (u : ℤ → U) (x : X) :
    cocycleEquiv f hf n u x = cocycle f n u x := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cocycleEquiv, ih]

private lemma cocycleEquiv_add {X U : Type*} (f : X → U → X)
    (hf : ∀ a, Function.Bijective (fiberMap f a)) (a b : ℕ) (u : ℤ → U) :
    cocycleEquiv f hf (a + b) u =
      (cocycleEquiv f hf b u).trans (cocycleEquiv f hf a (shift (b : ℤ) u)) := by
  ext x
  simp [cocycle_add]

/-- Two-sided cocycle $\Phi_{k, \mathbf{u}}(x)$ for all $k \in \mathbb{Z}$ when every fiber map
$f_a$ is bijective. -/
def twoSidedCocycle {X U : Type*} (f : X → U → X)
    (hf : ∀ a, Function.Bijective (fiberMap f a)) (k : ℤ) (u : ℤ → U) (x : X) : X :=
  match k with
  | Int.ofNat n => cocycle f n u x
  | Int.negSucc m => (cocycleEquiv f hf (m + 1) (shift (Int.negSucc m) u)).symm x

/-- Definitional expansion of `twoSidedCocycle`. -/
theorem twoSidedCocycle_def {X U : Type*} (f : X → U → X)
    (hf : ∀ a, Function.Bijective (fiberMap f a)) (k : ℤ) (u : ℤ → U) (x : X) :
    twoSidedCocycle f hf k u x =
      match k with
      | Int.ofNat n => cocycle f n u x
      | Int.negSucc m => (cocycleEquiv f hf (m + 1) (shift (Int.negSucc m) u)).symm x := rfl

@[simp]
theorem twoSidedCocycle_ofNat {X U : Type*} (f : X → U → X)
    (hf : ∀ a, Function.Bijective (fiberMap f a)) (n : ℕ) (u : ℤ → U) (x : X) :
    twoSidedCocycle f hf (n : ℤ) u x = cocycle f n u x := rfl

@[simp]
theorem twoSidedCocycle_zero {X U : Type*} (f : X → U → X)
    (hf : ∀ a, Function.Bijective (fiberMap f a)) (u : ℤ → U) (x : X) :
    twoSidedCocycle f hf 0 u x = x := rfl

private lemma twoSidedCocycle_neg_nat {X U : Type*} (f : X → U → X)
    (hf : ∀ a, Function.Bijective (fiberMap f a)) (n : ℕ) (u : ℤ → U) (x : X) :
    twoSidedCocycle f hf (-(n : ℤ)) u x =
      (cocycleEquiv f hf n (shift (-(n : ℤ)) u)).symm x := by
  cases n with
  | zero => simp [cocycleEquiv]
  | succ m =>
    have hneg : -((m + 1 : ℕ) : ℤ) = Int.negSucc m := rfl
    rw [hneg, twoSidedCocycle_def]

private lemma twoSidedCocycle_add_nat {X U : Type*} (f : X → U → X)
    (hf : ∀ a, Function.Bijective (fiberMap f a)) (k : ℤ) (n : ℕ) (u : ℤ → U) (x : X) :
    twoSidedCocycle f hf (k + (n : ℤ)) u x =
      twoSidedCocycle f hf k (shift (n : ℤ) u) (twoSidedCocycle f hf (n : ℤ) u x) := by
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · rw [← Nat.cast_add, twoSidedCocycle_ofNat, twoSidedCocycle_ofNat, twoSidedCocycle_ofNat,
      cocycle_add]
  · by_cases hmn : m ≤ n
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
      have hidx : -(m : ℤ) + ((m + d : ℕ) : ℤ) = (d : ℤ) := by push_cast; ring
      have hsh : shift (-(m : ℤ)) (shift ((m + d : ℕ) : ℤ) u) = shift (d : ℤ) u := by
        rw [← shift_add, add_comm ((m + d : ℕ) : ℤ), hidx]
      rw [hidx, twoSidedCocycle_ofNat, twoSidedCocycle_neg_nat, hsh, twoSidedCocycle_ofNat]
      apply (cocycleEquiv f hf m (shift (d : ℤ) u)).injective
      rw [Equiv.apply_symm_apply, ← cocycleEquiv_apply f hf, ← Equiv.trans_apply,
        ← cocycleEquiv_add, cocycleEquiv_apply f hf]
    · have hnm : n ≤ m := Nat.le_of_not_ge hmn
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
      have hidx : -((n + d : ℕ) : ℤ) + (n : ℤ) = -(d : ℤ) := by push_cast; ring
      have hsh : shift (-((n + d : ℕ) : ℤ)) (shift (n : ℤ) u) = shift (-(d : ℤ)) u := by
        rw [← shift_add, add_comm (n : ℤ), hidx]
      rw [hidx, twoSidedCocycle_neg_nat, twoSidedCocycle_neg_nat, hsh, twoSidedCocycle_ofNat]
      apply (cocycleEquiv f hf (n + d) (shift (-(d : ℤ)) u)).injective
      rw [Equiv.apply_symm_apply, cocycleEquiv_add, Equiv.trans_apply]
      have hsh2 : shift (d : ℤ) (shift (-(d : ℤ)) u) = u := by
        rw [← shift_add, neg_add_cancel, shift_zero]
      rw [hsh2, Equiv.apply_symm_apply, cocycleEquiv_apply f hf]

/-- Two-sided cocycle law
$\Phi_{k_1 + k_2, \mathbf{u}}(x) = \Phi_{k_1, \sigma^{k_2}(\mathbf{u})}(\Phi_{k_2, \mathbf{u}}(x))$
for all $k_1, k_2 \in \mathbb{Z}$. -/
theorem twoSidedCocycle_add {X U : Type*} (f : X → U → X)
    (hf : ∀ a, Function.Bijective (fiberMap f a)) (k₁ k₂ : ℤ) (u : ℤ → U) (x : X) :
    twoSidedCocycle f hf (k₁ + k₂) u x =
      twoSidedCocycle f hf k₁ (shift k₂ u) (twoSidedCocycle f hf k₂ u x) := by
  rcases Int.eq_nat_or_neg k₂ with ⟨n, rfl | rfl⟩
  · exact twoSidedCocycle_add_nat f hf k₁ n u x
  · have hstep := twoSidedCocycle_add_nat f hf (k₁ + -(n : ℤ)) n (shift (-(n : ℤ)) u)
      (twoSidedCocycle f hf (-(n : ℤ)) u x)
    have hcancel : twoSidedCocycle f hf (n : ℤ) (shift (-(n : ℤ)) u)
        (twoSidedCocycle f hf (-(n : ℤ)) u x) = x := by
      rw [twoSidedCocycle_neg_nat, twoSidedCocycle_ofNat, ← cocycleEquiv_apply f hf,
        Equiv.apply_symm_apply]
    have hsh : shift (n : ℤ) (shift (-(n : ℤ)) u) = u := by
      rw [← shift_add, neg_add_cancel, shift_zero]
    rw [neg_add_cancel_right, hsh, hcancel] at hstep
    exact hstep.symm

end SkewProductCocycle

end Papers.arxiv_2309_04728
