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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.MetricSpace.PiNat

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Find

/-!
# Core Definitions for Iterations of Projections on Sequence Spaces

This module defines the ultrametric sequence space $K = \{0, \dots, N-1\}^{\mathbb{N}}$,
quasi-periodic and quasi-normal sequences, the greedy $L$-partition, and the decomposition and
extension sets studied in the topological and metric analysis of alternating projection orderings.

## Main declarations

- `SeqSpace`: the product space $\mathbb{N} \to \mathrm{Fin}\, N$ with the `PiNat` ultrametric.
- `IsQuasiPeriodic`, `quasiPeriod`: quasi-periodic sequences and their minimal window length.
- `IsQuasiNormal`, `quasiNormalSet`: quasi-normal sequences $\mathcal{N}$.
- `HasFullBlockAt`, `greedyIndex`, `HasGreedyPartition`, `greedyPart`, `GreedyPartitionAtMost`:
  blocks containing all alphabet symbols and the greedy $L$-partition.
- `smallSumSet`, `shortGreedySet`: decomposition sets $\mathcal{A}_{L,M}$ and $\mathcal{B}_{L,k}$.
- `HasBlockBound`, `boundedGapSet`, `unionBoundedGapSet`: gap-bounded partition sets
  $\mathcal{N}_{L,c}$ and $\mathcal{N}_0$.
- `IsAdmissiblePartition`, `IsWeightFamily`, `IsDivergentWeightFamily`, `HasWeightedDiv`,
  `weightedQuasiNormalSet`, `weightedSmallSumSet`: weighted quasi-normal sequences
  $\mathcal{N}_f$ and their decomposition sets.
- `finiteOccSetAt`, `finiteOccSet`: sequences with finite occurrence of some symbol.

## Source correspondence

Formalizes the definitions from `arXiv:2311.04663v1` (`MostIterationsOfProjectionsConverge.tex`,
Section 1 `\label{def:quasi_normal}`, Section 2, Section 3
`\label{lem:greedy_L_partition_is_greedy_family_of_fLr}`, and Section 4
`\label{sec:finite_index_occurrence}`), indexing sequences from $0$ with alphabet `Fin N`.
-/

public section

open Filter Topology

namespace Papers.arxiv_2311_04663

/-! ### Metric and Baire Properties of Sequence Spaces -/

/-- The space $K = \{0, \dots, N-1\}^{\mathbb{N}}$ of infinite sequences over `Fin N`. -/
abbrev SeqSpace (N : ℕ) := ℕ → Fin N

/-- The ultrametric structure on `SeqSpace N` with distance
$d(x, y) = 2^{-\mathrm{firstDiff}(x, y)}$. -/
noncomputable scoped instance instMetricSpaceSeqSpace (N : ℕ) : MetricSpace (SeqSpace N) :=
  PiNat.metricSpace

/-- Membership in the open ball of radius $(1/2)^j$ around `x` in `SeqSpace N` is equivalent to
agreement on all indices `i ≤ j`. -/
theorem mem_ball_piNat_iff {N : ℕ} {x y : SeqSpace N} {j : ℕ} :
    y ∈ Metric.ball x ((1 / 2 : ℝ) ^ j) ↔ ∀ i ≤ j, y i = x i := by
  rw [Metric.mem_ball]
  constructor
  · intro h i hi
    exact PiNat.apply_eq_of_dist_lt h hi
  · intro h
    have hcyl : y ∈ PiNat.cylinder x (j + 1) := by
      rw [PiNat.mem_cylinder_iff]
      intro i hi
      exact h i (Nat.lt_succ_iff.mp hi)
    have hle : dist y x ≤ (1 / 2 : ℝ) ^ (j + 1) := PiNat.mem_cylinder_iff_dist_le.mp hcyl
    refine hle.trans_lt ?_
    exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self j)

/-- Membership in the open ball of radius $(1/2)^m$ around `x` in `SeqSpace N` is equivalent to
agreement on all indices `i < m + 1`. -/
theorem mem_ball_piNat_lt_iff {N : ℕ} {x y : SeqSpace N} {m : ℕ} :
    y ∈ Metric.ball x ((1 / 2 : ℝ) ^ m) ↔ ∀ i < m + 1, y i = x i := by
  rw [mem_ball_piNat_iff]
  exact ⟨fun h i hi ↦ h i (Nat.lt_succ_iff.mp hi), fun h i hi ↦ h i (Nat.lt_succ_iff.mpr hi)⟩

/-- `SeqSpace N` is a complete metric space. -/
theorem completeSpace_seqSpace (N : ℕ) : CompleteSpace (SeqSpace N) :=
  PiNat.completeSpace

/-- `SeqSpace N` is a Baire space. -/
theorem baireSpace_seqSpace (N : ℕ) : BaireSpace (SeqSpace N) := by
  have hcomp : CompleteSpace (SeqSpace N) := completeSpace_seqSpace N
  exact inferInstance

/-- When $2 \le N$, `SeqSpace N` has no isolated points. -/
theorem noIsolatedPoints_seqSpace {N : ℕ} (hN : 2 ≤ N) (x : SeqSpace N) : (𝓝[≠] x).NeBot := by
  have hNpos : 0 < N := by omega
  let diffVal : ℕ → Fin N := fun n ↦ ⟨((x n).val + 1) % N, Nat.mod_lt _ hNpos⟩
  have hdiff_ne : ∀ n : ℕ, diffVal n ≠ x n := by
    intro n h
    have hval : ((x n).val + 1) % N = (x n).val := congrArg Fin.val h
    have hxlt : (x n).val < N := (x n).isLt
    by_cases hlt : (x n).val + 1 < N
    · rw [Nat.mod_eq_of_lt hlt] at hval
      omega
    · have heq : (x n).val + 1 = N := by omega
      rw [heq, Nat.mod_self] at hval
      omega
  let y : ℕ → SeqSpace N := fun n ↦ Function.update x n (diffVal n)
  have hy_ne : ∀ n : ℕ, y n ∈ ({x} : Set (SeqSpace N))ᶜ := by
    intro n hmem
    have hxeq : y n = x := Set.mem_singleton_iff.mp hmem
    have hval : y n n = x n := congrFun hxeq n
    simp only [y, Function.update_self] at hval
    exact hdiff_ne n hval
  have hy_tendsto : Tendsto y atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨n, fun m hm ↦ ?_⟩
    have hcyl : y m ∈ PiNat.cylinder x m := PiNat.update_mem_cylinder x m (diffVal m)
    have hle1 : dist (y m) x ≤ (1 / 2 : ℝ) ^ m := PiNat.mem_cylinder_iff_dist_le.mp hcyl
    have hle2 : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    exact (hle1.trans hle2).trans_lt hn
  have hwithin : Tendsto y atTop (𝓝[≠] x) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within y hy_tendsto
      (Eventually.of_forall hy_ne)
  exact hwithin.neBot

/-! ### Full Blocks, Quasi-Periodic, and Quasi-Normal Sequences -/

/-- A sequence `x : SeqSpace N` has a full block of length `L` starting at index `r` if every
symbol in `Fin N` occurs among `x r, x (r + 1), ..., x (r + L - 1)`. -/
@[expose] def HasFullBlockAt {N : ℕ} (L : ℕ) (x : SeqSpace N) (r : ℕ) : Prop :=
  ∀ a : Fin N, ∃ i < L, x (r + i) = a

/-- Definitional unfolding of `HasFullBlockAt`. -/
theorem hasFullBlockAt_def {N : ℕ} (L : ℕ) (x : SeqSpace N) (r : ℕ) :
    HasFullBlockAt L x r = (∀ a : Fin N, ∃ i < L, x (r + i) = a) :=
  rfl

/-- Characterization of `HasFullBlockAt`. -/
theorem hasFullBlockAt_iff {N L : ℕ} {x : SeqSpace N} {r : ℕ} :
    HasFullBlockAt L x r ↔ ∀ a : Fin N, ∃ i < L, x (r + i) = a :=
  Iff.rfl

/-- If `x` has a full block of length `L` starting at `r`, then `N ≤ L`. -/
theorem hasFullBlockAt_card_le {N L : ℕ} {x : SeqSpace N} {r : ℕ}
    (h : HasFullBlockAt L x r) : N ≤ L := by
  have hsub : (Finset.univ : Finset (Fin N)) ⊆
      Finset.image (fun i ↦ x (r + i)) (Finset.range L) := by
    intro a _
    obtain ⟨i, hi, rfl⟩ := h a
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
  have hcard := Finset.card_le_card hsub
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard.trans (Finset.card_image_le.trans_eq (Finset.card_range L))

/-- Monotonicity of `HasFullBlockAt` in the block length `L`. -/
theorem HasFullBlockAt.mono {N L₁ L₂ r : ℕ} {x : SeqSpace N} (hL : L₁ ≤ L₂)
    (h : HasFullBlockAt L₁ x r) : HasFullBlockAt L₂ x r := by
  intro a
  obtain ⟨i, hi, hxa⟩ := h a
  exact ⟨i, hi.trans_le hL, hxa⟩

/-- Agreement of two sequences on indices `< r + L` preserves `HasFullBlockAt L · r`. -/
theorem hasFullBlockAt_iff_of_prefix_eq {N L r : ℕ} {x y : SeqSpace N}
    (hxy : ∀ i < r + L, y i = x i) :
    HasFullBlockAt L y r ↔ HasFullBlockAt L x r := by
  constructor <;> intro h a
  · obtain ⟨i, hi, hya⟩ := h a
    exact ⟨i, hi, by rw [← hxy (r + i) (by omega), hya]⟩
  · obtain ⟨i, hi, hxa⟩ := h a
    exact ⟨i, hi, by rw [hxy (r + i) (by omega), hxa]⟩

/-- A sequence `x : SeqSpace N` is quasi-periodic if there exists a positive window length `m`
such that every block of length `m` contains all symbols in `Fin N`. -/
@[expose] def IsQuasiPeriodic {N : ℕ} (x : SeqSpace N) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ k : ℕ, HasFullBlockAt m x k

/-- Definitional unfolding of `IsQuasiPeriodic`. -/
theorem isQuasiPeriodic_def {N : ℕ} (x : SeqSpace N) :
    IsQuasiPeriodic x = (∃ m : ℕ, 0 < m ∧ ∀ k : ℕ, HasFullBlockAt m x k) :=
  rfl

/-- Characterization of `IsQuasiPeriodic`. -/
theorem isQuasiPeriodic_iff {N : ℕ} {x : SeqSpace N} :
    IsQuasiPeriodic x ↔ ∃ m : ℕ, 0 < m ∧ ∀ k : ℕ, HasFullBlockAt m x k :=
  Iff.rfl

/-- The quasi-period of a sequence `x`, defined as the smallest positive window length `m` such
that every block of length `m` contains all symbols of `Fin N` (and `0` if `x` is not
quasi-periodic). -/
noncomputable def quasiPeriod {N : ℕ} (x : SeqSpace N) : ℕ := by
  classical
  exact if hx : IsQuasiPeriodic x then Nat.find hx else 0

/-- The quasi-period of a quasi-periodic sequence is positive. -/
theorem quasiPeriod_pos {N : ℕ} {x : SeqSpace N} (hx : IsQuasiPeriodic x) :
    0 < quasiPeriod x := by
  classical
  simp only [quasiPeriod, hx, ↓reduceDIte]
  exact (Nat.find_spec hx).1

/-- Every window of length `quasiPeriod x` in a quasi-periodic sequence contains all symbols
of `Fin N`. -/
theorem quasiPeriod_spec {N : ℕ} {x : SeqSpace N} (hx : IsQuasiPeriodic x) (k : ℕ) :
    HasFullBlockAt (quasiPeriod x) x k := by
  classical
  simp only [quasiPeriod, hx, ↓reduceDIte]
  exact (Nat.find_spec hx).2 k

/-- Minimality of `quasiPeriod x` among valid window lengths. -/
theorem quasiPeriod_min {N : ℕ} {x : SeqSpace N} {m : ℕ} (hm0 : 0 < m)
    (hm : ∀ k : ℕ, HasFullBlockAt m x k) : quasiPeriod x ≤ m := by
  classical
  have hx : IsQuasiPeriodic x := ⟨m, hm0, hm⟩
  simp only [quasiPeriod, hx, ↓reduceDIte]
  exact Nat.find_min' hx ⟨hm0, hm⟩

/-- A sequence of starting indices `r : ℕ → ℕ` is an admissible $L$-partition if consecutive
blocks of length `L` are disjoint, i.e., `r k + L ≤ r (k + 1)` for all `k`. -/
@[expose] def IsAdmissiblePartition (L : ℕ) (r : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, r k + L ≤ r (k + 1)

/-- Definitional unfolding of `IsAdmissiblePartition`. -/
theorem isAdmissiblePartition_def (L : ℕ) (r : ℕ → ℕ) :
    IsAdmissiblePartition L r = (∀ k : ℕ, r k + L ≤ r (k + 1)) :=
  rfl

/-- Characterization of `IsAdmissiblePartition`. -/
theorem isAdmissiblePartition_iff {L : ℕ} {r : ℕ → ℕ} :
    IsAdmissiblePartition L r ↔ ∀ k : ℕ, r k + L ≤ r (k + 1) :=
  Iff.rfl

/-- An admissible $L$-partition with `0 < L` is strictly increasing. -/
theorem IsAdmissiblePartition.strictMono {L : ℕ} {r : ℕ → ℕ} (hL : 0 < L)
    (hr : IsAdmissiblePartition L r) : StrictMono r := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have hk := hr k
  omega

/-- Linear lower bound `r 0 + k * L ≤ r k` for an admissible $L$-partition. -/
theorem IsAdmissiblePartition.le_add_mul {L : ℕ} {r : ℕ → ℕ}
    (hr : IsAdmissiblePartition L r) (k : ℕ) : r 0 + k * L ≤ r k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk := hr k
    have hmul : (k + 1) * L = k * L + L := Nat.succ_mul k L
    omega

/-- A sequence `x : SeqSpace N` is quasi-normal if there exist a block length `L > 0`, an
admissible $L$-partition `r` of full blocks, and a positive function `f : ℕ → ℝ` tending to
`+∞` such that $\sum_{k=0}^\infty \frac{1}{(r_k + 1) f(r_k)} = \infty$. -/
@[expose] def IsQuasiNormal {N : ℕ} (x : SeqSpace N) : Prop :=
  ∃ (L : ℕ) (r : ℕ → ℕ) (f : ℕ → ℝ),
    0 < L ∧ IsAdmissiblePartition L r ∧ (∀ k : ℕ, HasFullBlockAt L x (r k)) ∧
    (∀ n : ℕ, 0 < f n) ∧ Filter.Tendsto f Filter.atTop Filter.atTop ∧
    ¬ Summable (fun k : ℕ ↦ 1 / (((r k : ℝ) + 1) * f (r k)))

/-- Definitional unfolding of `IsQuasiNormal`. -/
theorem isQuasiNormal_def {N : ℕ} (x : SeqSpace N) :
    IsQuasiNormal x =
      (∃ (L : ℕ) (r : ℕ → ℕ) (f : ℕ → ℝ),
        0 < L ∧ IsAdmissiblePartition L r ∧ (∀ k : ℕ, HasFullBlockAt L x (r k)) ∧
        (∀ n : ℕ, 0 < f n) ∧ Filter.Tendsto f Filter.atTop Filter.atTop ∧
        ¬ Summable (fun k : ℕ ↦ 1 / (((r k : ℝ) + 1) * f (r k)))) :=
  rfl

/-- Characterization of `IsQuasiNormal`. -/
theorem isQuasiNormal_iff {N : ℕ} {x : SeqSpace N} :
    IsQuasiNormal x ↔
      ∃ (L : ℕ) (r : ℕ → ℕ) (f : ℕ → ℝ),
        0 < L ∧ IsAdmissiblePartition L r ∧ (∀ k : ℕ, HasFullBlockAt L x (r k)) ∧
        (∀ n : ℕ, 0 < f n) ∧ Filter.Tendsto f Filter.atTop Filter.atTop ∧
        ¬ Summable (fun k : ℕ ↦ 1 / (((r k : ℝ) + 1) * f (r k))) :=
  Iff.rfl

/-- The set $\mathcal{N} \subseteq K$ of all quasi-normal sequences. -/
@[expose] def quasiNormalSet (N : ℕ) : Set (SeqSpace N) :=
  {x : SeqSpace N | IsQuasiNormal x}

/-- Membership in `quasiNormalSet N`. -/
@[simp]
theorem mem_quasiNormalSet_iff {N : ℕ} {x : SeqSpace N} :
    x ∈ quasiNormalSet N ↔ IsQuasiNormal x :=
  Iff.rfl

/-! ### Greedy $L$-Partition -/

/-- The `k`-th starting index of the greedy $L$-partition of `x` (0-indexed), returning `none` if
fewer than `k + 1` disjoint full blocks of length `L` exist or `L = 0`. -/
noncomputable def greedyIndex {N : ℕ} (L : ℕ) (x : SeqSpace N) : ℕ → Option ℕ
  | 0 => by
      classical
      exact if h : 0 < L ∧ ∃ r : ℕ, HasFullBlockAt L x r then some (Nat.find h.2) else none
  | k + 1 => by
      classical
      exact match greedyIndex L x k with
      | none => none
      | some rPrev =>
          if h : ∃ r : ℕ, rPrev + L ≤ r ∧ HasFullBlockAt L x r then some (Nat.find h) else none

/-- The greedy $L$-partition of `x` exists if `greedyIndex L x k` is defined for all `k`. -/
@[expose] def HasGreedyPartition {N : ℕ} (L : ℕ) (x : SeqSpace N) : Prop :=
  ∀ k : ℕ, (greedyIndex L x k).isSome

/-- Definitional unfolding of `HasGreedyPartition`. -/
theorem hasGreedyPartition_def {N : ℕ} (L : ℕ) (x : SeqSpace N) :
    HasGreedyPartition L x = (∀ k : ℕ, (greedyIndex L x k).isSome) :=
  rfl

/-- Characterization of `HasGreedyPartition`. -/
theorem hasGreedyPartition_iff {N L : ℕ} {x : SeqSpace N} :
    HasGreedyPartition L x ↔ ∀ k : ℕ, (greedyIndex L x k).isSome :=
  Iff.rfl

/-- The `k`-th starting index of the greedy $L$-partition of `x`, defaulting to `0` when the
`k`-th block does not exist. -/
@[expose] noncomputable def greedyPart {N : ℕ} (L : ℕ) (x : SeqSpace N) (k : ℕ) : ℕ :=
  (greedyIndex L x k).getD 0

/-- Definitional unfolding of `greedyPart`. -/
theorem greedyPart_def {N : ℕ} (L : ℕ) (x : SeqSpace N) (k : ℕ) :
    greedyPart L x k = (greedyIndex L x k).getD 0 :=
  rfl

/-- The greedy $L$-partition of `x` exists up to at most `k` blocks (0-indexed), i.e., the
`k`-th block is undefined. -/
@[expose] def GreedyPartitionAtMost {N : ℕ} (L k : ℕ) (x : SeqSpace N) : Prop :=
  greedyIndex L x k = none

/-- Definitional unfolding of `GreedyPartitionAtMost`. -/
theorem greedyPartitionAtMost_def {N : ℕ} (L k : ℕ) (x : SeqSpace N) :
    GreedyPartitionAtMost L k x = (greedyIndex L x k = none) :=
  rfl

/-- Equivalence between `GreedyPartitionAtMost L k x` and `greedyIndex L x k = none`. -/
@[simp]
theorem greedyPartitionAtMost_iff_isNone {N L k : ℕ} {x : SeqSpace N} :
    GreedyPartitionAtMost L k x ↔ greedyIndex L x k = none :=
  Iff.rfl

/-- When `(greedyIndex L x k).isSome`, `greedyIndex L x k = some (greedyPart L x k)`. -/
theorem greedyIndex_eq_some_greedyPart {N L k : ℕ} {x : SeqSpace N}
    (hk : (greedyIndex L x k).isSome) :
    greedyIndex L x k = some (greedyPart L x k) := by
  cases h : greedyIndex L x k with
  | none => simp [h] at hk
  | some r => simp [greedyPart, h]

/-- Existence criterion for the 0-th greedy block. -/
theorem greedyIndex_zero_isSome_iff {N L : ℕ} {x : SeqSpace N} :
    (greedyIndex L x 0).isSome ↔ 0 < L ∧ ∃ r : ℕ, HasFullBlockAt L x r := by
  classical
  simp only [greedyIndex]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Existence criterion for the `(k + 1)`-th greedy block. -/
theorem greedyIndex_succ_isSome_iff {N L k : ℕ} {x : SeqSpace N} :
    (greedyIndex L x (k + 1)).isSome ↔
      (greedyIndex L x k).isSome ∧
      ∃ r : ℕ, greedyPart L x k + L ≤ r ∧ HasFullBlockAt L x r := by
  classical
  cases h : greedyIndex L x k with
  | none =>
    simp [greedyIndex, h]
  | some rPrev =>
    have hp : greedyPart L x k = rPrev := by simp [greedyPart, h]
    simp only [greedyIndex, h, hp, Option.isSome_some, true_and]
    split_ifs with hex
    · simp [hex]
    · simp [hex]

/-- Existence of the `k₂`-th greedy block implies existence of the `k₁`-th greedy block for
`k₁ ≤ k₂`. -/
theorem greedyIndex_isSome_mono {N L k₁ k₂ : ℕ} {x : SeqSpace N} (hk : k₁ ≤ k₂)
    (h : (greedyIndex L x k₂).isSome) : (greedyIndex L x k₁).isSome := by
  induction hk with
  | refl => exact h
  | @step m _ ih => exact ih (greedyIndex_succ_isSome_iff.mp h).1

/-- Monotonicity of `GreedyPartitionAtMost` in `k`. -/
theorem GreedyPartitionAtMost.mono {N L k₁ k₂ : ℕ} {x : SeqSpace N} (hk : k₁ ≤ k₂)
    (h : GreedyPartitionAtMost L k₁ x) : GreedyPartitionAtMost L k₂ x := by
  rw [greedyPartitionAtMost_iff_isNone] at h ⊢
  by_contra hne
  have hsome : (greedyIndex L x k₂).isSome := Option.isSome_iff_ne_none.mpr hne
  have hsome1 := greedyIndex_isSome_mono hk hsome
  simp [h] at hsome1

/-- If `(greedyIndex L x k).isSome`, then `0 < L`. -/
theorem greedyPart_pos_L {N L k : ℕ} {x : SeqSpace N} (hk : (greedyIndex L x k).isSome) :
    0 < L :=
  (greedyIndex_zero_isSome_iff.mp (greedyIndex_isSome_mono (Nat.zero_le k) hk)).1

/-- Every defined greedy block `greedyPart L x k` is a full block of length `L`. -/
theorem greedyPart_hasFullBlockAt {N L k : ℕ} {x : SeqSpace N}
    (hk : (greedyIndex L x k).isSome) : HasFullBlockAt L x (greedyPart L x k) := by
  classical
  cases k with
  | zero =>
    have h0 := greedyIndex_zero_isSome_iff.mp hk
    rw [greedyPart_def, greedyIndex, dite_eq_left h0, Option.getD_some]
    exact Nat.find_spec h0.2
  | succ k =>
    have hsucc := greedyIndex_succ_isSome_iff.mp hk
    have hprev := greedyIndex_eq_some_greedyPart hsucc.1
    rw [greedyPart_def, greedyIndex, hprev]
    dsimp only
    rw [dite_eq_left hsucc.2, Option.getD_some]
    exact (Nat.find_spec hsucc.2).2

/-- Consecutive defined greedy blocks are disjoint with separation at least `L`. -/
theorem greedyPart_step {N L k : ℕ} {x : SeqSpace N}
    (hk : (greedyIndex L x (k + 1)).isSome) :
    greedyPart L x k + L ≤ greedyPart L x (k + 1) := by
  classical
  have hsucc := greedyIndex_succ_isSome_iff.mp hk
  have hprev := greedyIndex_eq_some_greedyPart hsucc.1
  conv_rhs => rw [greedyPart_def, greedyIndex, hprev]
  dsimp only
  rw [dite_eq_left hsucc.2, Option.getD_some]
  exact (Nat.find_spec hsucc.2).1

/-- If `HasGreedyPartition L x`, then `greedyPart L x` is an admissible $L$-partition. -/
theorem greedyPart_isAdmissiblePartition {N L : ℕ} {x : SeqSpace N}
    (hx : HasGreedyPartition L x) : IsAdmissiblePartition L (greedyPart L x) :=
  fun k ↦ greedyPart_step (hx (k + 1))

/-- If `HasGreedyPartition L x`, then `greedyPart L x` is strictly increasing. -/
theorem greedyPart_strictMono {N L : ℕ} {x : SeqSpace N}
    (hx : HasGreedyPartition L x) : StrictMono (greedyPart L x) :=
  (greedyPart_isAdmissiblePartition hx).strictMono (greedyPart_pos_L (hx 0))

/-- Monotonicity of `greedyPart L x` on defined indices `j ≤ k`. -/
theorem greedyPart_mono_of_le {N L j k : ℕ} {x : SeqSpace N}
    (hk : (greedyIndex L x k).isSome) (hjk : j ≤ k) :
    greedyPart L x j ≤ greedyPart L x k := by
  induction hjk with
  | refl => exact le_rfl
  | @step m _ ih =>
    have hstep := greedyPart_step hk
    have hm_some := greedyIndex_isSome_mono (Nat.le_succ m) hk
    exact (ih hm_some).trans ((Nat.le_add_right _ _).trans hstep)

/-- Minimality of `greedyPart L x 0` among all full blocks of length `L` when `0 < L`. -/
theorem greedyPart_zero_min {N L r : ℕ} {x : SeqSpace N} (hL : 0 < L)
    (hr : HasFullBlockAt L x r) : greedyPart L x 0 ≤ r := by
  classical
  have h0 : 0 < L ∧ ∃ r' : ℕ, HasFullBlockAt L x r' := ⟨hL, ⟨r, hr⟩⟩
  rw [greedyPart_def, greedyIndex, dite_eq_left h0, Option.getD_some]
  exact Nat.find_min' h0.2 hr

/-- Minimality of `greedyPart L x (k + 1)` among full blocks starting at
`r ≥ greedyPart L x k + L`. -/
theorem greedyPart_succ_min {N L k r : ℕ} {x : SeqSpace N}
    (hk : (greedyIndex L x k).isSome) (hstep : greedyPart L x k + L ≤ r)
    (hr : HasFullBlockAt L x r) : greedyPart L x (k + 1) ≤ r := by
  classical
  have hprev := greedyIndex_eq_some_greedyPart hk
  have hex : ∃ r' : ℕ, greedyPart L x k + L ≤ r' ∧ HasFullBlockAt L x r' := ⟨r, hstep, hr⟩
  rw [greedyPart_def, greedyIndex, hprev]
  dsimp only
  rw [dite_eq_left hex, Option.getD_some]
  exact Nat.find_min' hex ⟨hstep, hr⟩

/-- A sequence fails to have an infinite greedy $L$-partition if and only if its greedy
$L$-partition exists up to at most `k` blocks for some `k : ℕ`. -/
theorem not_hasGreedyPartition_iff_exists_atMost {N L : ℕ} {x : SeqSpace N} :
    ¬ HasGreedyPartition L x ↔ ∃ k : ℕ, GreedyPartitionAtMost L k x := by
  simp only [HasGreedyPartition, GreedyPartitionAtMost, not_forall, Option.not_isSome_iff_eq_none]

/-- Prefix invariance of the greedy $L$-partition: if `x` and `y` agree on all indices strictly
before `greedyPart L x k + L`, then their greedy indices agree up to `k`. -/
theorem greedyIndex_eq_of_prefix_eq {N L k : ℕ} {x y : SeqSpace N}
    (hk : (greedyIndex L x k).isSome)
    (hxy : ∀ i < greedyPart L x k + L, y i = x i)
    {j : ℕ} (hj : j ≤ k) :
    greedyIndex L y j = greedyIndex L x j := by
  have hL : 0 < L := greedyPart_pos_L hk
  induction j with
  | zero =>
    have hk0 : (greedyIndex L x 0).isSome := greedyIndex_isSome_mono (Nat.zero_le k) hk
    have hle0 : greedyPart L x 0 ≤ greedyPart L x k := greedyPart_mono_of_le hk (Nat.zero_le k)
    have hpref0 : ∀ i < greedyPart L x 0 + L, y i = x i :=
      fun i hi ↦ hxy i (hi.trans_le (by omega))
    have hfull_x0 : HasFullBlockAt L x (greedyPart L x 0) := greedyPart_hasFullBlockAt hk0
    have hfull_y0 : HasFullBlockAt L y (greedyPart L x 0) :=
      (hasFullBlockAt_iff_of_prefix_eq hpref0).mpr hfull_x0
    have hy0_some : (greedyIndex L y 0).isSome :=
      greedyIndex_zero_isSome_iff.mpr ⟨hL, ⟨greedyPart L x 0, hfull_y0⟩⟩
    have hy_le_x : greedyPart L y 0 ≤ greedyPart L x 0 := greedyPart_zero_min hL hfull_y0
    have hpref_y0 : ∀ i < greedyPart L y 0 + L, y i = x i :=
      fun i hi ↦ hpref0 i (hi.trans_le (by omega))
    have hfull_xy0 : HasFullBlockAt L x (greedyPart L y 0) :=
      (hasFullBlockAt_iff_of_prefix_eq hpref_y0).mp (greedyPart_hasFullBlockAt hy0_some)
    have hx_le_y : greedyPart L x 0 ≤ greedyPart L y 0 := greedyPart_zero_min hL hfull_xy0
    have heq : greedyPart L y 0 = greedyPart L x 0 := le_antisymm hy_le_x hx_le_y
    rw [greedyIndex_eq_some_greedyPart hy0_some, greedyIndex_eq_some_greedyPart hk0, heq]
  | succ j ih =>
    have hj_le : j ≤ k := Nat.le_of_succ_le hj
    have ih_eq := ih hj_le
    have hxj_some : (greedyIndex L x j).isSome := greedyIndex_isSome_mono hj_le hk
    have hyj_some : (greedyIndex L y j).isSome := by rw [ih_eq]; exact hxj_some
    have hpj_eq : greedyPart L y j = greedyPart L x j := by
      simp only [greedyPart, ih_eq]
    have hxsucc_some : (greedyIndex L x (j + 1)).isSome := greedyIndex_isSome_mono hj hk
    have hlesucc : greedyPart L x (j + 1) ≤ greedyPart L x k := greedyPart_mono_of_le hk hj
    have hpref_succ : ∀ i < greedyPart L x (j + 1) + L, y i = x i :=
      fun i hi ↦ hxy i (hi.trans_le (by omega))
    have hstep_x : greedyPart L x j + L ≤ greedyPart L x (j + 1) := greedyPart_step hxsucc_some
    have hfull_x : HasFullBlockAt L x (greedyPart L x (j + 1)) :=
      greedyPart_hasFullBlockAt hxsucc_some
    have hfull_y : HasFullBlockAt L y (greedyPart L x (j + 1)) :=
      (hasFullBlockAt_iff_of_prefix_eq hpref_succ).mpr hfull_x
    have hysucc_some : (greedyIndex L y (j + 1)).isSome :=
      greedyIndex_succ_isSome_iff.mpr
        ⟨hyj_some, ⟨greedyPart L x (j + 1), by rw [hpj_eq]; exact hstep_x, hfull_y⟩⟩
    have hy_le_x : greedyPart L y (j + 1) ≤ greedyPart L x (j + 1) :=
      greedyPart_succ_min hyj_some (by rw [hpj_eq]; exact hstep_x) hfull_y
    have hpref_ysucc : ∀ i < greedyPart L y (j + 1) + L, y i = x i :=
      fun i hi ↦ hpref_succ i (hi.trans_le (by omega))
    have hfull_xy : HasFullBlockAt L x (greedyPart L y (j + 1)) :=
      (hasFullBlockAt_iff_of_prefix_eq hpref_ysucc).mp (greedyPart_hasFullBlockAt hysucc_some)
    have hstep_y : greedyPart L x j + L ≤ greedyPart L y (j + 1) := by
      rw [← hpj_eq]
      exact greedyPart_step hysucc_some
    have hx_le_y : greedyPart L x (j + 1) ≤ greedyPart L y (j + 1) :=
      greedyPart_succ_min hxj_some hstep_y hfull_xy
    have heq : greedyPart L y (j + 1) = greedyPart L x (j + 1) := le_antisymm hy_le_x hx_le_y
    rw [greedyIndex_eq_some_greedyPart hysucc_some, greedyIndex_eq_some_greedyPart hxsucc_some, heq]

/-- Prefix invariance of `greedyPart`: if `x` and `y` agree on all indices strictly before
`greedyPart L x k + L`, then `greedyPart L y j = greedyPart L x j` for all `j ≤ k`. -/
theorem greedyPart_eq_of_prefix_eq {N L k : ℕ} {x y : SeqSpace N}
    (hk : (greedyIndex L x k).isSome)
    (hxy : ∀ i < greedyPart L x k + L, y i = x i)
    {j : ℕ} (hj : j ≤ k) :
    greedyPart L y j = greedyPart L x j := by
  simp only [greedyPart, greedyIndex_eq_of_prefix_eq hk hxy hj]

/-! ### Decomposition and Extension Sets -/

/-- The set $\mathcal{A}_{L,M}$ of sequences whose greedy $L$-partition exists and has reciprocal
sum strictly less than $\frac{1}{L}\log M$. -/
@[expose] def smallSumSet (N L M : ℕ) : Set (SeqSpace N) :=
  {x : SeqSpace N | HasGreedyPartition L x ∧
    Summable (fun k : ℕ ↦ 1 / ((greedyPart L x k : ℝ) + 1)) ∧
    (∑' k : ℕ, 1 / ((greedyPart L x k : ℝ) + 1)) < (1 / (L : ℝ)) * Real.log M}

/-- Membership in `smallSumSet N L M`. -/
@[simp]
theorem mem_smallSumSet_iff {N L M : ℕ} {x : SeqSpace N} :
    x ∈ smallSumSet N L M ↔
      HasGreedyPartition L x ∧
      Summable (fun k : ℕ ↦ 1 / ((greedyPart L x k : ℝ) + 1)) ∧
      (∑' k : ℕ, 1 / ((greedyPart L x k : ℝ) + 1)) < (1 / (L : ℝ)) * Real.log M :=
  Iff.rfl

/-- The set $\mathcal{B}_{L,k}$ of sequences whose greedy $L$-partition exists up to at most
`k` blocks. -/
@[expose] def shortGreedySet (N L k : ℕ) : Set (SeqSpace N) :=
  {x : SeqSpace N | GreedyPartitionAtMost L k x}

/-- Membership in `shortGreedySet N L k`. -/
@[simp]
theorem mem_shortGreedySet_iff {N L k : ℕ} {x : SeqSpace N} :
    x ∈ shortGreedySet N L k ↔ GreedyPartitionAtMost L k x :=
  Iff.rfl

/-- A sequence `x : SeqSpace N` satisfies the cumulative gap bound `p : ℕ → ℝ` at block length `L`
if there exists an admissible $L$-partition `r` of full blocks with cumulative gap
$r_k - k L \le p(k)$ for every `k`. -/
@[expose] def HasBlockBound {N : ℕ} (p : ℕ → ℝ) (L : ℕ) (x : SeqSpace N) : Prop :=
  ∃ r : ℕ → ℕ, 0 < L ∧ IsAdmissiblePartition L r ∧
    (∀ k : ℕ, HasFullBlockAt L x (r k)) ∧
    ∀ k : ℕ, (r k : ℝ) ≤ (k : ℝ) * L + p k

/-- Definitional unfolding of `HasBlockBound`. -/
theorem hasBlockBound_def {N : ℕ} (p : ℕ → ℝ) (L : ℕ) (x : SeqSpace N) :
    HasBlockBound p L x =
      (∃ r : ℕ → ℕ, 0 < L ∧ IsAdmissiblePartition L r ∧
        (∀ k : ℕ, HasFullBlockAt L x (r k)) ∧
        ∀ k : ℕ, (r k : ℝ) ≤ (k : ℝ) * L + p k) :=
  rfl

/-- Characterization of `HasBlockBound`. -/
theorem hasBlockBound_iff {N L : ℕ} {p : ℕ → ℝ} {x : SeqSpace N} :
    HasBlockBound p L x ↔
      ∃ r : ℕ → ℕ, 0 < L ∧ IsAdmissiblePartition L r ∧
        (∀ k : ℕ, HasFullBlockAt L x (r k)) ∧
        ∀ k : ℕ, (r k : ℝ) ≤ (k : ℝ) * L + p k :=
  Iff.rfl

/-- The set $\mathcal{N}_{L,c}$ of sequences satisfying the cumulative gap bound `p` at block
length `L`. -/
@[expose] def boundedGapSet (N : ℕ) (p : ℕ → ℝ) (L : ℕ) : Set (SeqSpace N) :=
  {x : SeqSpace N | HasBlockBound p L x}

/-- Membership in `boundedGapSet N p L`. -/
@[simp]
theorem mem_boundedGapSet_iff {N L : ℕ} {p : ℕ → ℝ} {x : SeqSpace N} :
    x ∈ boundedGapSet N p L ↔ HasBlockBound p L x :=
  Iff.rfl

/-- The union $\mathcal{N}_0 = \bigcup_{L \in \mathbb{N}} \bigcup_{c \in C} \mathcal{N}_{L,c}$
over all block lengths `L` and parameter indices `c : C`. -/
@[expose] def unionBoundedGapSet {C : Type*} (N : ℕ) (p : C → ℕ → ℝ) : Set (SeqSpace N) :=
  ⋃ (L : ℕ) (c : C), boundedGapSet N (p c) L

/-- Membership in `unionBoundedGapSet N p`. -/
@[simp]
theorem mem_unionBoundedGapSet_iff {C : Type*} {N : ℕ} {p : C → ℕ → ℝ} {x : SeqSpace N} :
    x ∈ unionBoundedGapSet N p ↔ ∃ (L : ℕ) (c : C), x ∈ boundedGapSet N (p c) L := by
  simp [unionBoundedGapSet]

/-- A parametrized family $f^L_r : \mathbb{N} \to \mathbb{R}$ ($L \ge N$, $r \in \mathcal{P}_L$)
is a weight family if each $f^L_r$ is strictly positive, diverges to $+\infty$, and is monotone
under pointwise domination of admissible partitions: $r_k \le \tilde{r}_k \implies
f^L_r(r_k) \le f^L_{\tilde{r}}(\tilde{r}_k)$. -/
@[expose] def IsWeightFamily (N : ℕ) (f : ℕ → (ℕ → ℕ) → ℕ → ℝ) : Prop :=
  ∀ L : ℕ, N ≤ L →
    (∀ r : ℕ → ℕ, IsAdmissiblePartition L r → ∀ t : ℕ, 0 < f L r t) ∧
    (∀ r : ℕ → ℕ, IsAdmissiblePartition L r → Filter.Tendsto (f L r) Filter.atTop Filter.atTop) ∧
    (∀ r r' : ℕ → ℕ, IsAdmissiblePartition L r → IsAdmissiblePartition L r' →
      ∀ k : ℕ, r k ≤ r' k → f L r (r k) ≤ f L r' (r' k))

/-- Definitional unfolding of `IsWeightFamily`. -/
theorem isWeightFamily_def (N : ℕ) (f : ℕ → (ℕ → ℕ) → ℕ → ℝ) :
    IsWeightFamily N f =
      (∀ L : ℕ, N ≤ L →
        (∀ r : ℕ → ℕ, IsAdmissiblePartition L r → ∀ t : ℕ, 0 < f L r t) ∧
        (∀ r : ℕ → ℕ, IsAdmissiblePartition L r →
          Filter.Tendsto (f L r) Filter.atTop Filter.atTop) ∧
        (∀ r r' : ℕ → ℕ, IsAdmissiblePartition L r → IsAdmissiblePartition L r' →
          ∀ k : ℕ, r k ≤ r' k → f L r (r k) ≤ f L r' (r' k))) :=
  rfl

/-- Characterization of `IsWeightFamily`. -/
theorem isWeightFamily_iff {N : ℕ} {f : ℕ → (ℕ → ℕ) → ℕ → ℝ} :
    IsWeightFamily N f ↔
      ∀ L : ℕ, N ≤ L →
        (∀ r : ℕ → ℕ, IsAdmissiblePartition L r → ∀ t : ℕ, 0 < f L r t) ∧
        (∀ r : ℕ → ℕ, IsAdmissiblePartition L r →
          Filter.Tendsto (f L r) Filter.atTop Filter.atTop) ∧
        (∀ r r' : ℕ → ℕ, IsAdmissiblePartition L r → IsAdmissiblePartition L r' →
          ∀ k : ℕ, r k ≤ r' k → f L r (r k) ≤ f L r' (r' k)) :=
  Iff.rfl

/-- A weight family `f` is divergent if in addition for every $r \in \mathcal{P}_N$ and shift
$k \in \mathbb{N}$, the arithmetic progression $i \mapsto k + i N$ satisfies
$\sum_{i=0}^\infty \frac{1}{(k + i N + 1) f^N_r(k + i N)} = \infty$. -/
@[expose] def IsDivergentWeightFamily (N : ℕ) (f : ℕ → (ℕ → ℕ) → ℕ → ℝ) : Prop :=
  IsWeightFamily N f ∧
  ∀ r : ℕ → ℕ, IsAdmissiblePartition N r → ∀ k : ℕ,
    ¬ Summable (fun i : ℕ ↦ 1 / (((k + i * N : ℝ) + 1) * f N r (k + i * N)))

/-- Definitional unfolding of `IsDivergentWeightFamily`. -/
theorem isDivergentWeightFamily_def (N : ℕ) (f : ℕ → (ℕ → ℕ) → ℕ → ℝ) :
    IsDivergentWeightFamily N f =
      (IsWeightFamily N f ∧
      ∀ r : ℕ → ℕ, IsAdmissiblePartition N r → ∀ k : ℕ,
        ¬ Summable (fun i : ℕ ↦ 1 / (((k + i * N : ℝ) + 1) * f N r (k + i * N)))) :=
  rfl

/-- Characterization of `IsDivergentWeightFamily`. -/
theorem isDivergentWeightFamily_iff {N : ℕ} {f : ℕ → (ℕ → ℕ) → ℕ → ℝ} :
    IsDivergentWeightFamily N f ↔
      IsWeightFamily N f ∧
      ∀ r : ℕ → ℕ, IsAdmissiblePartition N r → ∀ k : ℕ,
        ¬ Summable (fun i : ℕ ↦ 1 / (((k + i * N : ℝ) + 1) * f N r (k + i * N))) :=
  Iff.rfl

/-- Property $P_{L,f}(x)$: there exists an admissible $L$-partition `r` of full blocks of `x`
such that $\sum_{k=0}^\infty \frac{1}{(r_k + 1) f^L_r(r_k)} = \infty$. -/
@[expose] def HasWeightedDiv {N : ℕ} (f : ℕ → (ℕ → ℕ) → ℕ → ℝ) (L : ℕ) (x : SeqSpace N) : Prop :=
  ∃ r : ℕ → ℕ, 0 < L ∧ IsAdmissiblePartition L r ∧
    (∀ k : ℕ, HasFullBlockAt L x (r k)) ∧
    ¬ Summable (fun k : ℕ ↦ 1 / (((r k : ℝ) + 1) * f L r (r k)))

/-- Definitional unfolding of `HasWeightedDiv`. -/
theorem hasWeightedDiv_def {N : ℕ} (f : ℕ → (ℕ → ℕ) → ℕ → ℝ) (L : ℕ) (x : SeqSpace N) :
    HasWeightedDiv f L x =
      (∃ r : ℕ → ℕ, 0 < L ∧ IsAdmissiblePartition L r ∧
        (∀ k : ℕ, HasFullBlockAt L x (r k)) ∧
        ¬ Summable (fun k : ℕ ↦ 1 / (((r k : ℝ) + 1) * f L r (r k)))) :=
  rfl

/-- Characterization of `HasWeightedDiv`. -/
theorem hasWeightedDiv_iff {N L : ℕ} {f : ℕ → (ℕ → ℕ) → ℕ → ℝ} {x : SeqSpace N} :
    HasWeightedDiv f L x ↔
      ∃ r : ℕ → ℕ, 0 < L ∧ IsAdmissiblePartition L r ∧
        (∀ k : ℕ, HasFullBlockAt L x (r k)) ∧
        ¬ Summable (fun k : ℕ ↦ 1 / (((r k : ℝ) + 1) * f L r (r k))) :=
  Iff.rfl

/-- The generalized quasi-normal set $\mathcal{N}_f$ associated to a weight family `f`. -/
@[expose] def weightedQuasiNormalSet (N : ℕ) (f : ℕ → (ℕ → ℕ) → ℕ → ℝ) : Set (SeqSpace N) :=
  {x : SeqSpace N | ∃ L : ℕ, N ≤ L ∧ HasWeightedDiv f L x}

/-- Membership in `weightedQuasiNormalSet N f`. -/
@[simp]
theorem mem_weightedQuasiNormalSet_iff {N : ℕ} {f : ℕ → (ℕ → ℕ) → ℕ → ℝ} {x : SeqSpace N} :
    x ∈ weightedQuasiNormalSet N f ↔ ∃ L : ℕ, N ≤ L ∧ HasWeightedDiv f L x :=
  Iff.rfl

/-- The weighted decomposition set $\mathcal{A}_{L,M,f}$ of sequences whose greedy $L$-partition
exists and has $f$-weighted reciprocal sum strictly less than `M`. -/
@[expose] def weightedSmallSumSet (N : ℕ) (f : ℕ → (ℕ → ℕ) → ℕ → ℝ) (L M : ℕ) : Set (SeqSpace N) :=
  {x : SeqSpace N | HasGreedyPartition L x ∧
    Summable (fun k : ℕ ↦
      1 / (((greedyPart L x k : ℝ) + 1) * f L (greedyPart L x) (greedyPart L x k))) ∧
    (∑' k : ℕ,
      1 / (((greedyPart L x k : ℝ) + 1) * f L (greedyPart L x) (greedyPart L x k))) < (M : ℝ)}

/-- Membership in `weightedSmallSumSet N f L M`. -/
@[simp]
theorem mem_weightedSmallSumSet_iff {N L M : ℕ} {f : ℕ → (ℕ → ℕ) → ℕ → ℝ} {x : SeqSpace N} :
    x ∈ weightedSmallSumSet N f L M ↔
      HasGreedyPartition L x ∧
      Summable (fun k : ℕ ↦
        1 / (((greedyPart L x k : ℝ) + 1) * f L (greedyPart L x) (greedyPart L x k))) ∧
      (∑' k : ℕ,
        1 / (((greedyPart L x k : ℝ) + 1) * f L (greedyPart L x) (greedyPart L x k))) < (M : ℝ) :=
  Iff.rfl

/-- The set $\mathcal{F}_{n,M}$ of sequences in `SeqSpace N` in which the symbol `n : Fin N`
occurs strictly fewer than `M` times. -/
@[expose] def finiteOccSetAt (N : ℕ) (n : Fin N) (M : ℕ) : Set (SeqSpace N) :=
  {x : SeqSpace N | ∃ S : Finset ℕ, S.card < M ∧ ∀ k : ℕ, x k = n → k ∈ S}

/-- Membership in `finiteOccSetAt N n M`. -/
@[simp]
theorem mem_finiteOccSetAt_iff {N M : ℕ} {n : Fin N} {x : SeqSpace N} :
    x ∈ finiteOccSetAt N n M ↔ ∃ S : Finset ℕ, S.card < M ∧ ∀ k : ℕ, x k = n → k ∈ S :=
  Iff.rfl

/-- The set $\mathcal{F}$ of sequences in `SeqSpace N` in which some symbol `n : Fin N` occurs
only finitely many times. -/
@[expose] def finiteOccSet (N : ℕ) : Set (SeqSpace N) :=
  ⋃ (n : Fin N) (M : ℕ), finiteOccSetAt N n M

/-- Membership in `finiteOccSet N`. -/
@[simp]
theorem mem_finiteOccSet_iff {N : ℕ} {x : SeqSpace N} :
    x ∈ finiteOccSet N ↔ ∃ (n : Fin N) (M : ℕ), x ∈ finiteOccSetAt N n M := by
  simp [finiteOccSet]

end Papers.arxiv_2311_04663
