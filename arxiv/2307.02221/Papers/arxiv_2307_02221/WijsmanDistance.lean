module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria del Pilar Romero de la Rosa, "On
   set-convergence statistically modulated", arXiv:2307.02221, https://arxiv.org/abs/2307.02221.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Hyperspace.NonemptyCloseds
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Wijsman Distance Geometry, Boundedness, and Metric Space Witnesses

This module develops the point-to-set distance geometry, classical Wijsman convergence, Wijsman
boundedness, non-isolated point sequence extraction, and concrete metric space witnesses on the
hyperspace `TopologicalSpace.NonemptyCloseds X` ($\mathrm{CL}(X)$) of nonempty closed subsets of a
metric (or pseudometric) space $X$, under standard Lean axioms.

## Main declarations

- **Wijsman distance geometry on `NonemptyCloseds X`**:
  - `Papers.arxiv_2307_02221.infDist_nonneg`,
    `Papers.arxiv_2307_02221.infDist_le_infDist_add_dist`,
    `Papers.arxiv_2307_02221.abs_infDist_sub_infDist_le_dist`,
    `Papers.arxiv_2307_02221.infDist_le_dist_of_mem`,
    `Papers.arxiv_2307_02221.infDist_zero_of_mem`, `Papers.arxiv_2307_02221.infDist_lt_iff`,
    `Papers.arxiv_2307_02221.le_infDist_iff`,
    `Papers.arxiv_2307_02221.infDist_le_infDist_of_le`: nonnegativity, $1$-Lipschitz triangle
    bounds, upper/lower point-distance bounds, and inclusion antitonicity for
    `x ↦ Metric.infDist x (A : Set X)`.
  - `Papers.arxiv_2307_02221.infDist_singleton`,
    `Papers.arxiv_2307_02221.infDist_eq_zero_iff_mem`,
    `Papers.arxiv_2307_02221.nonemptyCloseds_eq_of_forall_infDist_eq`: singleton distance
    evaluation, zero-distance membership characterization, and uniqueness of nonempty closed sets
    from their distance functions $x \mapsto d(x, A)$.
  - `Papers.arxiv_2307_02221.twoPointSetSeq`, `Papers.arxiv_2307_02221.twoPointSetSeq_def`,
    `Papers.arxiv_2307_02221.twoPointSetSeq_of_mem`,
    `Papers.arxiv_2307_02221.twoPointSetSeq_of_notMem`,
    `Papers.arxiv_2307_02221.infDist_twoPointSetSeq`,
    `Papers.arxiv_2307_02221.abs_infDist_twoPointSetSeq_sub`,
    `Papers.arxiv_2307_02221.abs_infDist_twoPointSetSeq_sub_self`: two-valued singleton sequences
    $B_k \in \{\{p\}, \{q\}\}$ and exact point-to-set distance difference formulas.
- **Classical Wijsman convergence and Wijsman boundedness**:
  - `Papers.arxiv_2307_02221.IsWijsmanConv`, `Papers.arxiv_2307_02221.isWijsmanConv_def`,
    `Papers.arxiv_2307_02221.isWijsmanConv_iff`, `Papers.arxiv_2307_02221.isWijsmanConv_const`,
    `Papers.arxiv_2307_02221.IsWijsmanConv.unique`,
    `Papers.arxiv_2307_02221.IsWijsmanConv.eventually_abs_infDist_sub_lt`,
    `Papers.arxiv_2307_02221.IsWijsmanConv.finite_setOf_abs_infDist_sub_gt`,
    `Papers.arxiv_2307_02221.isWijsmanConv_singleton_of_tendsto`,
    `Papers.arxiv_2307_02221.isWijsmanConv_singleton_iff`,
    `Papers.arxiv_2307_02221.blockPointSeq`, `Papers.arxiv_2307_02221.blockSingletonSeq`,
    `Papers.arxiv_2307_02221.isWijsmanConv_blockSingletonSeq_of_tendsto`,
    `Papers.arxiv_2307_02221.isWijsmanConv_singleton_of_blocks`: classical Wijsman convergence,
    uniqueness of limits, singleton convergence, and block-piecewise singleton convergence.
  - `Papers.arxiv_2307_02221.IsWijsmanBounded`, `Papers.arxiv_2307_02221.isWijsmanBounded_def`,
    `Papers.arxiv_2307_02221.isWijsmanBounded_iff`,
    `Papers.arxiv_2307_02221.isWijsmanBounded_iff_forall_nat`,
    `Papers.arxiv_2307_02221.isWijsmanBounded_iff_isBounded_range`,
    `Papers.arxiv_2307_02221.isWijsmanBounded_of_exists`,
    `Papers.arxiv_2307_02221.isWijsmanBounded_iff_exists`,
    `Papers.arxiv_2307_02221.IsWijsmanConv.isWijsmanBounded`,
    `Papers.arxiv_2307_02221.isWijsmanBounded_const`,
    `Papers.arxiv_2307_02221.isWijsmanBounded_const_top_real`,
    `Papers.arxiv_2307_02221.not_isBounded_top_real`: Wijsman boundedness, single-point
    characterization via the triangle inequality, boundedness of Wijsman convergent sequences, and
    the unbounded-set witness $A_n = \mathbb{R}$ in $\mathrm{CL}(\mathbb{R})$.
- **Non-isolated point sequence extraction and concrete metric witnesses**:
  - `Papers.arxiv_2307_02221.exists_seq_dist_pos_strictAnti_tendsto_zero`,
    `Papers.arxiv_2307_02221.accPt_zero_of_normedSpace`,
    `Papers.arxiv_2307_02221.accPt_zero_real`,
    `Papers.arxiv_2307_02221.accPt_zero_complex`: extraction of a sequence with strictly positive,
    strictly decreasing distances tending to $0$ around any non-isolated point, and accumulation
    point witnesses at $0$ in every nontrivial real normed space (in particular $\mathbb{R}$ and
    $\mathbb{C}$).
  - `Papers.arxiv_2307_02221.TwoPointReal`, `Papers.arxiv_2307_02221.twoPointZero`,
    `Papers.arxiv_2307_02221.twoPointOne`, `Papers.arxiv_2307_02221.instNontrivialTwoPointReal`,
    `Papers.arxiv_2307_02221.dist_twoPointReal_eq_zero_or_one`,
    `Papers.arxiv_2307_02221.infDist_twoPointReal_eq_zero_or_one`,
    `Papers.arxiv_2307_02221.abs_infDist_sub_infDist_twoPointReal_eq_zero_or_one`,
    `Papers.arxiv_2307_02221.not_accPt_twoPointReal`: the discrete two-point Euclidean subspace
    $\{0, 1\} \subseteq \mathbb{R}$ on which all point-to-set distances and distance differences
    take values in $\{0, 1\}$.

## Source correspondence

- Source preprint: Maria del Pilar Romero de la Rosa, *On set-convergence statistically modulated*,
  `arXiv:2307.02221`.
  - Section 1 (`main.tex`, lines 118–128): hyperspace $\mathrm{CL}(X)$ of nonempty closed subsets,
    point-to-set distance $d(x, A)$, and classical Wijsman convergence (`IsWijsmanConv`).
  - Section 2 (`main.tex`, lines 229–256, 295–316, 358–370): two-valued singleton sequences
    (`twoPointSetSeq`), Wijsman boundedness (`IsWijsmanBounded`), single-point triangle-inequality
    reduction (`isWijsmanBounded_iff_exists`), Wijsman boundedness without set boundedness
    (`isWijsmanBounded_const_top_real`, `not_isBounded_top_real`), and block-piecewise shrinking
    singleton sequences (`blockSingletonSeq`, `isWijsmanConv_singleton_of_blocks`).
  - Section 3 (`main.tex`, lines 456–491, 532–553): lacunary two-point and shrinking-distance
    block constructions and metric space specialization to $\mathbb{R}$, $\mathbb{C}$, and spaces
    admitting a non-isolated point (`exists_seq_dist_pos_strictAnti_tendsto_zero`,
    `accPt_zero_of_normedSpace`, `accPt_zero_real`, `accPt_zero_complex`).

## Formalization Notes

- Following standard hyperspace conventions (Beer 1993; Bhardwaj, Dhawan, and Dovgoshey 2017),
  $\mathrm{CL}(X)$ denotes the family of **nonempty** closed subsets
  (`TopologicalSpace.NonemptyCloseds X`), so that $d(x, A) < \infty$ is finite and
  $d(x, A) = 0 \iff x \in A$ holds for all $A \in \mathrm{CL}(X)$.
- In Section 2 and Section 3, converse constructions producing sequences in
  $WS^f \cap WI \setminus WN^f$ (or $WS_\theta^f \cap WI_\theta \setminus WN_\theta^f$) require
  distances $d(x_0, y_k) > 0$ strictly decreasing to $0$, which exists whenever $X$ admits a
  non-isolated point (`AccPt x₀ (Filter.principal Set.univ)`). On the nontrivial discrete metric
  space `TwoPointReal` ($\{0, 1\} \subseteq \mathbb{R}$),
  `abs_infDist_sub_infDist_twoPointReal_eq_zero_or_one` shows $|d(x, A) - d(x, B)| \in \{0, 1\}$
  for all $A, B \in \mathrm{CL}(\{0, 1\})$ and $x \in \{0, 1\}$.
-/

@[expose] public section

open Bornology Filter Function Set Topology

namespace Papers.arxiv_2307_02221

/-! ### 1. Wijsman distance geometry on `TopologicalSpace.NonemptyCloseds X` -/

section PseudoMetricGeometry

variable {X : Type*} [PseudoMetricSpace X]

/-- Point-to-set distance $d(x, A)$ to a nonempty closed subset $A \in \mathrm{CL}(X)$ is
nonnegative. -/
theorem infDist_nonneg (A : TopologicalSpace.NonemptyCloseds X) (x : X) :
    0 ≤ Metric.infDist x (A : Set X) :=
  Metric.infDist_nonneg

/-- Triangle inequality for the point-to-set distance to $A \in \mathrm{CL}(X)$:
$d(x, A) \le d(y, A) + d(x, y)$. -/
theorem infDist_le_infDist_add_dist (A : TopologicalSpace.NonemptyCloseds X) (x y : X) :
    Metric.infDist x (A : Set X) ≤ Metric.infDist y (A : Set X) + dist x y := by
  have hsub : Metric.infDist x (A : Set X) - dist x y ≤ Metric.infDist y (A : Set X) := by
    rw [Metric.le_infDist A.nonempty]
    intro a ha
    linarith [Metric.infDist_le_dist_of_mem (x := x) ha, dist_triangle x y a]
  linarith

/-- The distance function $x \mapsto d(x, A)$ on $A \in \mathrm{CL}(X)$ is $1$-Lipschitz:
$|d(x, A) - d(y, A)| \le d(x, y)$. -/
theorem abs_infDist_sub_infDist_le_dist (A : TopologicalSpace.NonemptyCloseds X) (x y : X) :
    |Metric.infDist x (A : Set X) - Metric.infDist y (A : Set X)| ≤ dist x y := by
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · linarith [infDist_le_infDist_add_dist A x y]
  · have h := infDist_le_infDist_add_dist A y x
    rw [dist_comm] at h
    linarith

/-- The distance $d(x, A)$ to $A \in \mathrm{CL}(X)$ is bounded above by $d(x, a)$ for every member
$a \in A$. -/
theorem infDist_le_dist_of_mem {A : TopologicalSpace.NonemptyCloseds X} {x a : X} (ha : a ∈ A) :
    Metric.infDist x (A : Set X) ≤ dist x a :=
  Metric.infDist_le_dist_of_mem ha

/-- If $x \in A$ for $A \in \mathrm{CL}(X)$, then $d(x, A) = 0$. -/
theorem infDist_zero_of_mem {A : TopologicalSpace.NonemptyCloseds X} {x : X} (hx : x ∈ A) :
    Metric.infDist x (A : Set X) = 0 :=
  Metric.infDist_zero_of_mem hx

/-- For $A \in \mathrm{CL}(X)$, $d(x, A) < r$ if and only if some $a \in A$ satisfies
$d(x, a) < r$. -/
theorem infDist_lt_iff (A : TopologicalSpace.NonemptyCloseds X) (x : X) (r : ℝ) :
    Metric.infDist x (A : Set X) < r ↔ ∃ a ∈ A, dist x a < r :=
  Metric.infDist_lt_iff A.nonempty

/-- For $A \in \mathrm{CL}(X)$, $r \le d(x, A)$ if and only if $r \le d(x, a)$ for every $a \in A$.
-/
theorem le_infDist_iff (A : TopologicalSpace.NonemptyCloseds X) (x : X) {r : ℝ} :
    r ≤ Metric.infDist x (A : Set X) ↔ ∀ a ∈ A, r ≤ dist x a :=
  Metric.le_infDist A.nonempty

/-- Point-to-set distance on $\mathrm{CL}(X)$ is antitone with respect to subset inclusion. -/
theorem infDist_le_infDist_of_le {A B : TopologicalSpace.NonemptyCloseds X} (hAB : A ≤ B)
    (x : X) : Metric.infDist x (B : Set X) ≤ Metric.infDist x (A : Set X) :=
  Metric.infDist_le_infDist_of_subset hAB A.nonempty

end PseudoMetricGeometry

section MetricGeometry

variable {X : Type*} [MetricSpace X]

/-- The point-to-set distance from $x$ to the singleton $\{y\} \in \mathrm{CL}(X)$ equals
$d(x, y)$. -/
theorem infDist_singleton (x y : X) :
    Metric.infDist x (TopologicalSpace.NonemptyCloseds.singleton y : Set X) = dist x y := by
  simp

/-- For a nonempty closed subset $A \in \mathrm{CL}(X)$ of a metric space, $d(x, A) = 0$ if and only
if $x \in A$. -/
theorem infDist_eq_zero_iff_mem (A : TopologicalSpace.NonemptyCloseds X) (x : X) :
    Metric.infDist x (A : Set X) = 0 ↔ x ∈ A :=
  (A.isClosed.mem_iff_infDist_zero A.nonempty).symm

/-- Pointwise equality of distance functions $x \mapsto d(x, A)$ uniquely determines
$A \in \mathrm{CL}(X)$. -/
theorem nonemptyCloseds_eq_of_forall_infDist_eq {A B : TopologicalSpace.NonemptyCloseds X}
    (h : ∀ x : X, Metric.infDist x (A : Set X) = Metric.infDist x (B : Set X)) : A = B := by
  ext x
  change x ∈ A ↔ x ∈ B
  rw [← infDist_eq_zero_iff_mem, ← infDist_eq_zero_iff_mem, h x]

end MetricGeometry

/-! ### Two-valued singleton sequences `twoPointSetSeq` -/

section TwoPointSetSeqTop

variable {X : Type*} [TopologicalSpace X] [T1Space X]

/-- Two-valued singleton sequence in $\mathrm{CL}(X)$ equal to $\{q\}$ for $k \in S$ and $\{p\}$ for
$k \notin S$. -/
noncomputable def twoPointSetSeq (p q : X) (S : Set ℕ) (k : ℕ) :
    TopologicalSpace.NonemptyCloseds X :=
  @ite _ (k ∈ S) (Classical.propDecidable (k ∈ S))
    (TopologicalSpace.NonemptyCloseds.singleton q)
    (TopologicalSpace.NonemptyCloseds.singleton p)

/-- Definitional unfolding of `twoPointSetSeq`. -/
theorem twoPointSetSeq_def (p q : X) (S : Set ℕ) (k : ℕ) :
    twoPointSetSeq p q S k =
      @ite _ (k ∈ S) (Classical.propDecidable (k ∈ S))
        (TopologicalSpace.NonemptyCloseds.singleton q)
        (TopologicalSpace.NonemptyCloseds.singleton p) :=
  rfl

@[simp, grind =]
theorem twoPointSetSeq_of_mem {p q : X} {S : Set ℕ} {k : ℕ} (hk : k ∈ S) :
    twoPointSetSeq p q S k = TopologicalSpace.NonemptyCloseds.singleton q := by
  rw [twoPointSetSeq_def]
  split_ifs
  rfl

@[simp, grind =]
theorem twoPointSetSeq_of_notMem {p q : X} {S : Set ℕ} {k : ℕ} (hk : k ∉ S) :
    twoPointSetSeq p q S k = TopologicalSpace.NonemptyCloseds.singleton p := by
  rw [twoPointSetSeq_def]
  split_ifs
  rfl

end TwoPointSetSeqTop

section TwoPointSetSeqMetric

variable {X : Type*} [MetricSpace X]

/-- Point-to-set distance from $x$ to `twoPointSetSeq p q S k`: equals $d(x, q)$ if $k \in S$ and
$d(x, p)$ otherwise. -/
theorem infDist_twoPointSetSeq (p q : X) (S : Set ℕ) (x : X) (k : ℕ) :
    Metric.infDist x (twoPointSetSeq p q S k : Set X) =
      @ite ℝ (k ∈ S) (Classical.propDecidable (k ∈ S)) (dist x q) (dist x p) := by
  split_ifs with hk
  · simp [hk]
  · simp [hk]

/-- Exact distance difference formula between `twoPointSetSeq p q S k` and $\{p\}$ at an arbitrary
point $x \in X$: equals $|d(x, q) - d(x, p)|$ if $k \in S$, and $0$ otherwise. -/
theorem abs_infDist_twoPointSetSeq_sub (p q : X) (S : Set ℕ) (x : X) (k : ℕ) :
    |Metric.infDist x (twoPointSetSeq p q S k : Set X) -
        Metric.infDist x (TopologicalSpace.NonemptyCloseds.singleton p : Set X)| =
      @ite ℝ (k ∈ S) (Classical.propDecidable (k ∈ S)) |dist x q - dist x p| 0 := by
  split_ifs with hk
  · simp [hk]
  · simp [hk]

/-- At the base point $x = p$, the distance difference between `twoPointSetSeq p q S k` and $\{p\}$
equals $d(p, q)$ if $k \in S$, and $0$ otherwise. -/
theorem abs_infDist_twoPointSetSeq_sub_self (p q : X) (S : Set ℕ) (k : ℕ) :
    |Metric.infDist p (twoPointSetSeq p q S k : Set X) -
        Metric.infDist p (TopologicalSpace.NonemptyCloseds.singleton p : Set X)| =
      @ite ℝ (k ∈ S) (Classical.propDecidable (k ∈ S)) (dist p q) 0 := by
  rw [abs_infDist_twoPointSetSeq_sub]
  split_ifs with hk
  · simp [abs_of_nonneg dist_nonneg]
  · rfl

/-- Evaluation of `abs_infDist_twoPointSetSeq_sub` when $k \in S$. -/
theorem abs_infDist_twoPointSetSeq_sub_of_mem {p q : X} {S : Set ℕ} (x : X) {k : ℕ}
    (hk : k ∈ S) :
    |Metric.infDist x (twoPointSetSeq p q S k : Set X) -
        Metric.infDist x (TopologicalSpace.NonemptyCloseds.singleton p : Set X)| =
      |dist x q - dist x p| := by
  simp [hk]

/-- Evaluation of `abs_infDist_twoPointSetSeq_sub` when $k \notin S$. -/
theorem abs_infDist_twoPointSetSeq_sub_of_notMem {p q : X} {S : Set ℕ} (x : X) {k : ℕ}
    (hk : k ∉ S) :
    |Metric.infDist x (twoPointSetSeq p q S k : Set X) -
        Metric.infDist x (TopologicalSpace.NonemptyCloseds.singleton p : Set X)| = 0 := by
  simp [hk]

/-- Evaluation of `abs_infDist_twoPointSetSeq_sub_self` when $k \in S$. -/
theorem abs_infDist_twoPointSetSeq_sub_self_of_mem {p q : X} {S : Set ℕ} {k : ℕ} (hk : k ∈ S) :
    |Metric.infDist p (twoPointSetSeq p q S k : Set X) -
        Metric.infDist p (TopologicalSpace.NonemptyCloseds.singleton p : Set X)| = dist p q := by
  simp [hk, abs_of_nonneg dist_nonneg]

/-- Evaluation of `abs_infDist_twoPointSetSeq_sub_self` when $k \notin S$. -/
theorem abs_infDist_twoPointSetSeq_sub_self_of_notMem {p q : X} {S : Set ℕ} {k : ℕ}
    (hk : k ∉ S) :
    |Metric.infDist p (twoPointSetSeq p q S k : Set X) -
        Metric.infDist p (TopologicalSpace.NonemptyCloseds.singleton p : Set X)| = 0 := by
  simp [hk]

end TwoPointSetSeqMetric

/-! ### 2. Classical Wijsman convergence and Wijsman boundedness -/

section WijsmanConvPseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- Classical Wijsman convergence of a sequence $A : \mathbb{N} \to \mathrm{CL}(X)$ to
$L \in \mathrm{CL}(X)$: for every $x \in X$, $d(x, A_n) \to d(x, L)$ as $n \to \infty$. -/
def IsWijsmanConv (A : ℕ → TopologicalSpace.NonemptyCloseds X)
    (L : TopologicalSpace.NonemptyCloseds X) : Prop :=
  ∀ x : X, Filter.Tendsto (fun n : ℕ ↦ Metric.infDist x (A n : Set X))
    Filter.atTop (𝓝 (Metric.infDist x (L : Set X)))

/-- Definitional unfolding of `IsWijsmanConv`. -/
theorem isWijsmanConv_def (A : ℕ → TopologicalSpace.NonemptyCloseds X)
    (L : TopologicalSpace.NonemptyCloseds X) :
    IsWijsmanConv A L =
      ∀ x : X, Filter.Tendsto (fun n : ℕ ↦ Metric.infDist x (A n : Set X))
        Filter.atTop (𝓝 (Metric.infDist x (L : Set X))) :=
  rfl

@[simp, grind =]
theorem isWijsmanConv_iff {A : ℕ → TopologicalSpace.NonemptyCloseds X}
    {L : TopologicalSpace.NonemptyCloseds X} :
    IsWijsmanConv A L ↔
      ∀ x : X, Filter.Tendsto (fun n : ℕ ↦ Metric.infDist x (A n : Set X))
        Filter.atTop (𝓝 (Metric.infDist x (L : Set X))) :=
  Iff.rfl

/-- Every constant sequence in $\mathrm{CL}(X)$ is Wijsman convergent to its constant value. -/
theorem isWijsmanConv_const (L : TopologicalSpace.NonemptyCloseds X) :
    IsWijsmanConv (fun _ ↦ L) L :=
  fun _ ↦ tendsto_const_nhds

/-- Under classical Wijsman convergence $A_n \to L$, for every $x \in X$ and $\varepsilon > 0$ one
eventually has $|d(x, A_n) - d(x, L)| < \varepsilon$. -/
theorem IsWijsmanConv.eventually_abs_infDist_sub_lt
    {A : ℕ → TopologicalSpace.NonemptyCloseds X} {L : TopologicalSpace.NonemptyCloseds X}
    (h : IsWijsmanConv A L) (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop,
      |Metric.infDist x (A n : Set X) - Metric.infDist x (L : Set X)| < ε := by
  simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp (h x)) ε hε

/-- Under classical Wijsman convergence $A_n \to L$, for every $x \in X$ and $\varepsilon > 0$ the
outlier index set $\{n \in \mathbb{N} \mid \varepsilon < |d(x, A_n) - d(x, L)|\}$ is finite. -/
theorem IsWijsmanConv.finite_setOf_abs_infDist_sub_gt
    {A : ℕ → TopologicalSpace.NonemptyCloseds X} {L : TopologicalSpace.NonemptyCloseds X}
    (h : IsWijsmanConv A L) (x : X) {ε : ℝ} (hε : 0 < ε) :
    {n : ℕ | ε < |Metric.infDist x (A n : Set X) - Metric.infDist x (L : Set X)|}.Finite := by
  have hev := h.eventually_abs_infDist_sub_lt x hε
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine (Set.finite_Iio N).subset fun n hn ↦ ?_
  change n < N
  by_contra hnN
  exact not_lt_of_ge (le_of_lt (hN n (le_of_not_gt hnN))) hn

end WijsmanConvPseudoMetric

section WijsmanConvMetric

variable {X : Type*} [MetricSpace X]

/-- Uniqueness of classical Wijsman limits in $\mathrm{CL}(X)$ over any metric space $X$. -/
theorem IsWijsmanConv.unique {A : ℕ → TopologicalSpace.NonemptyCloseds X}
    {L₁ L₂ : TopologicalSpace.NonemptyCloseds X}
    (h₁ : IsWijsmanConv A L₁) (h₂ : IsWijsmanConv A L₂) : L₁ = L₂ :=
  nonemptyCloseds_eq_of_forall_infDist_eq fun x ↦ tendsto_nhds_unique (h₁ x) (h₂ x)

/-- If $y_n \to x_0$ in $X$, then the singleton sequence $\{y_n\}$ in $\mathrm{CL}(X)$ converges to
$\{x_0\}$ in the classical Wijsman sense. -/
theorem isWijsmanConv_singleton_of_tendsto {y : ℕ → X} {x₀ : X}
    (hy : Filter.Tendsto y Filter.atTop (𝓝 x₀)) :
    IsWijsmanConv (fun n ↦ TopologicalSpace.NonemptyCloseds.singleton (y n))
      (TopologicalSpace.NonemptyCloseds.singleton x₀) := by
  intro x
  simp only [TopologicalSpace.NonemptyCloseds.coe_singleton, Metric.infDist_singleton]
  exact (continuous_const.dist continuous_id).continuousAt.tendsto.comp hy

/-- A sequence of singletons $\{y_n\}$ in $\mathrm{CL}(X)$ is Wijsman convergent to $\{x_0\}$ if and
only if $y_n \to x_0$ in $X$. -/
theorem isWijsmanConv_singleton_iff {y : ℕ → X} {x₀ : X} :
    IsWijsmanConv (fun n ↦ TopologicalSpace.NonemptyCloseds.singleton (y n))
      (TopologicalSpace.NonemptyCloseds.singleton x₀) ↔
      Filter.Tendsto y Filter.atTop (𝓝 x₀) := by
  refine ⟨fun h ↦ ?_, isWijsmanConv_singleton_of_tendsto⟩
  have hx₀ := h x₀
  simp only [TopologicalSpace.NonemptyCloseds.coe_singleton, Metric.infDist_singleton,
    dist_self] at hx₀
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hx₀) ε hε] with n hn
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm] using hn

end WijsmanConvMetric

/-! ### Block-piecewise singleton sequences -/

section BlockSingletonTop

variable {X : Type*}

/-- Point sequence taking the value $y_k$ on the least block $B_k$ containing $n$, and $x_0$ outside
$\bigcup_k B_k$. When the blocks $B_k$ are pairwise disjoint, this equals $y_k$ on every $B_k$. -/
noncomputable def blockPointSeq (x₀ : X) (y : ℕ → X) (B : ℕ → Set ℕ) (n : ℕ) : X :=
  @dite X (∃ k : ℕ, n ∈ B k) (Classical.propDecidable (∃ k : ℕ, n ∈ B k))
    (fun h ↦ y (@Nat.find (fun k ↦ n ∈ B k) (fun k ↦ Classical.propDecidable (n ∈ B k)) h))
    (fun _ ↦ x₀)

/-- Definitional unfolding of `blockPointSeq`. -/
theorem blockPointSeq_def (x₀ : X) (y : ℕ → X) (B : ℕ → Set ℕ) (n : ℕ) :
    blockPointSeq x₀ y B n =
      @dite X (∃ k : ℕ, n ∈ B k) (Classical.propDecidable (∃ k : ℕ, n ∈ B k))
        (fun h ↦ y (@Nat.find (fun k ↦ n ∈ B k) (fun k ↦ Classical.propDecidable (n ∈ B k)) h))
        (fun _ ↦ x₀) :=
  rfl

/-- On pairwise disjoint blocks $B_k$, `blockPointSeq x₀ y B n` evaluates to $y_k$ for $n \in B_k$.
-/
theorem blockPointSeq_of_mem {x₀ : X} {y : ℕ → X} {B : ℕ → Set ℕ}
    (hdisj : Pairwise (Disjoint on B)) {k n : ℕ} (hn : n ∈ B k) :
    blockPointSeq x₀ y B n = y k := by
  classical
  rw [blockPointSeq_def]
  have hex : ∃ m : ℕ, n ∈ B m := ⟨k, hn⟩
  have hdite :
      @dite X (∃ m : ℕ, n ∈ B m) (Classical.propDecidable _)
        (fun h ↦ y (@Nat.find (fun m ↦ n ∈ B m) (fun m ↦ Classical.propDecidable _) h))
        (fun _ ↦ x₀) =
      y (@Nat.find (fun m ↦ n ∈ B m) (fun m ↦ Classical.propDecidable _) hex) := by
    split_ifs
    rfl
  rw [hdite]
  set m := @Nat.find (fun m ↦ n ∈ B m) (fun m ↦ Classical.propDecidable _) hex
  have hm : n ∈ B m := @Nat.find_spec (fun m ↦ n ∈ B m) (fun m ↦ Classical.propDecidable _) hex
  by_cases hmk : m = k
  · rw [hmk]
  · exact False.elim ((hdisj hmk).le_bot ⟨hm, hn⟩)

/-- Outside all blocks $B_k$, `blockPointSeq x₀ y B n` evaluates to $x_0$. -/
theorem blockPointSeq_of_forall_notMem {x₀ : X} {y : ℕ → X} {B : ℕ → Set ℕ} {n : ℕ}
    (hn : ∀ k : ℕ, n ∉ B k) : blockPointSeq x₀ y B n = x₀ := by
  rw [blockPointSeq_def]
  split_ifs with h
  · obtain ⟨k, hk⟩ := h
    exact False.elim (hn k hk)
  · rfl

/-- Block-piecewise singleton sequence in $\mathrm{CL}(X)$ equal to $\{y_k\}$ on pairwise disjoint
blocks $B_k$ and $\{x_0\}$ outside $\bigcup_k B_k$. -/
noncomputable def blockSingletonSeq [TopologicalSpace X] [T1Space X]
    (x₀ : X) (y : ℕ → X) (B : ℕ → Set ℕ) (n : ℕ) : TopologicalSpace.NonemptyCloseds X :=
  TopologicalSpace.NonemptyCloseds.singleton (blockPointSeq x₀ y B n)

/-- Definitional unfolding of `blockSingletonSeq`. -/
theorem blockSingletonSeq_def [TopologicalSpace X] [T1Space X]
    (x₀ : X) (y : ℕ → X) (B : ℕ → Set ℕ) (n : ℕ) :
    blockSingletonSeq x₀ y B n =
      TopologicalSpace.NonemptyCloseds.singleton (blockPointSeq x₀ y B n) :=
  rfl

/-- On pairwise disjoint blocks $B_k$, `blockSingletonSeq x₀ y B n` equals $\{y_k\}$ for
$n \in B_k$. -/
theorem blockSingletonSeq_of_mem [TopologicalSpace X] [T1Space X]
    {x₀ : X} {y : ℕ → X} {B : ℕ → Set ℕ} (hdisj : Pairwise (Disjoint on B)) {k n : ℕ}
    (hn : n ∈ B k) :
    blockSingletonSeq x₀ y B n = TopologicalSpace.NonemptyCloseds.singleton (y k) := by
  rw [blockSingletonSeq_def, blockPointSeq_of_mem hdisj hn]

/-- Outside all blocks $B_k$, `blockSingletonSeq x₀ y B n` equals $\{x_0\}$. -/
theorem blockSingletonSeq_of_forall_notMem [TopologicalSpace X] [T1Space X]
    {x₀ : X} {y : ℕ → X} {B : ℕ → Set ℕ} {n : ℕ} (hn : ∀ k : ℕ, n ∉ B k) :
    blockSingletonSeq x₀ y B n = TopologicalSpace.NonemptyCloseds.singleton x₀ := by
  rw [blockSingletonSeq_def, blockPointSeq_of_forall_notMem hn]

end BlockSingletonTop

section BlockSingletonMetric

variable {X : Type*} [MetricSpace X]

private lemma exists_bound_of_finite_blocks {B : ℕ → Set ℕ} (hfin : ∀ k : ℕ, (B k).Finite)
    (K : ℕ) : ∃ N : ℕ, ∀ n ≥ N, ∀ k : ℕ, n ∈ B k → K ≤ k := by
  have hUfin : (⋃ k ∈ Set.Iio K, B k).Finite :=
    (Set.finite_Iio K).biUnion fun k _ ↦ hfin k
  obtain ⟨N, hN⟩ := hUfin.bddAbove
  refine ⟨N + 1, fun n hn k hnk ↦ ?_⟩
  by_contra hkK
  have hnU : n ∈ ⋃ m ∈ Set.Iio K, B m := Set.mem_biUnion (Nat.lt_of_not_ge hkK) hnk
  exact Nat.not_le_of_gt (lt_of_le_of_lt (hN hnU) (Nat.lt_succ_self N)) hn

/-- If every block $B_k \subseteq \mathbb{N}$ is finite and $y_k \to x_0$ in $X$, then
`blockPointSeq x₀ y B` converges to $x_0$. -/
theorem tendsto_blockPointSeq_of_tendsto {x₀ : X} {y : ℕ → X} {B : ℕ → Set ℕ}
    (hfin : ∀ k : ℕ, (B k).Finite) (hy : Filter.Tendsto y Filter.atTop (𝓝 x₀)) :
    Filter.Tendsto (blockPointSeq x₀ y B) Filter.atTop (𝓝 x₀) := by
  rw [Metric.tendsto_atTop] at hy ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := hy ε hε
  obtain ⟨N, hN⟩ := exists_bound_of_finite_blocks hfin K
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [blockPointSeq_def]
  split_ifs with hex
  · set m := @Nat.find (fun k ↦ n ∈ B k) (fun k ↦ Classical.propDecidable (n ∈ B k)) hex
    have hm_mem : n ∈ B m :=
      @Nat.find_spec (fun k ↦ n ∈ B k) (fun k ↦ Classical.propDecidable (n ∈ B k)) hex
    exact hK m (hN n hn m hm_mem)
  · simpa only [dist_self] using hε

/-- If every block $B_k \subseteq \mathbb{N}$ is finite and $y_k \to x_0$ in $X$, then
`blockSingletonSeq x₀ y B` converges in the classical Wijsman sense to $\{x_0\}$. -/
theorem isWijsmanConv_blockSingletonSeq_of_tendsto {x₀ : X} {y : ℕ → X} {B : ℕ → Set ℕ}
    (hfin : ∀ k : ℕ, (B k).Finite) (hy : Filter.Tendsto y Filter.atTop (𝓝 x₀)) :
    IsWijsmanConv (blockSingletonSeq x₀ y B) (TopologicalSpace.NonemptyCloseds.singleton x₀) :=
  isWijsmanConv_singleton_of_tendsto (tendsto_blockPointSeq_of_tendsto hfin hy)

/-- General block-piecewise singleton Wijsman convergence criterion: if $A_n = \{y_k\}$ on finite
blocks $B_k \subseteq \mathbb{N}$, $A_n = \{x_0\}$ outside $\bigcup_k B_k$, and $y_k \to x_0$, then
$A_n$ converges to $\{x_0\}$ in the classical Wijsman sense. -/
theorem isWijsmanConv_singleton_of_blocks {A : ℕ → TopologicalSpace.NonemptyCloseds X}
    {x₀ : X} {y : ℕ → X} {B : ℕ → Set ℕ}
    (hfin : ∀ k : ℕ, (B k).Finite)
    (hmem : ∀ k n : ℕ, n ∈ B k → A n = TopologicalSpace.NonemptyCloseds.singleton (y k))
    (hout : ∀ n : ℕ, (∀ k : ℕ, n ∉ B k) → A n = TopologicalSpace.NonemptyCloseds.singleton x₀)
    (hy : Filter.Tendsto y Filter.atTop (𝓝 x₀)) :
    IsWijsmanConv A (TopologicalSpace.NonemptyCloseds.singleton x₀) := by
  intro x
  rw [Metric.tendsto_atTop] at hy ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := hy ε hε
  obtain ⟨N, hN⟩ := exists_bound_of_finite_blocks hfin K
  refine ⟨N, fun n hn ↦ ?_⟩
  by_cases hex : ∃ k : ℕ, n ∈ B k
  · obtain ⟨k, hnk⟩ := hex
    rw [hmem k n hnk]
    simp only [TopologicalSpace.NonemptyCloseds.coe_singleton, Metric.infDist_singleton,
      Real.dist_eq]
    calc
      |dist x (y k) - dist x x₀| = |dist (y k) x - dist x₀ x| := by
        rw [dist_comm x (y k), dist_comm x x₀]
      _ ≤ dist (y k) x₀ := abs_dist_sub_le (y k) x₀ x
      _ < ε := hK k (hN n hn k hnk)
  · push Not at hex
    rw [hout n hex, dist_self]
    exact hε

/-- Distance difference at $x = x_0$ on pairwise disjoint blocks: for $n \in B_k$,
$|d(x_0, \mathrm{blockSingletonSeq}\; x_0\; y\; B\; n) - d(x_0, \{x_0\})| = d(x_0, y_k)$. -/
theorem abs_infDist_blockSingletonSeq_sub_self_of_mem {x₀ : X} {y : ℕ → X} {B : ℕ → Set ℕ}
    (hdisj : Pairwise (Disjoint on B)) {k n : ℕ} (hn : n ∈ B k) :
    |Metric.infDist x₀ (blockSingletonSeq x₀ y B n : Set X) -
        Metric.infDist x₀ (TopologicalSpace.NonemptyCloseds.singleton x₀ : Set X)| =
      dist x₀ (y k) := by
  rw [blockSingletonSeq_of_mem hdisj hn]
  simp [abs_of_nonneg dist_nonneg]

/-- Outside all blocks $B_k$, the distance difference between `blockSingletonSeq x₀ y B n` and
$\{x_0\}$ vanishes at every point $x \in X$. -/
theorem abs_infDist_blockSingletonSeq_sub_of_forall_notMem {x₀ : X} {y : ℕ → X} {B : ℕ → Set ℕ}
    (x : X) {n : ℕ} (hn : ∀ k : ℕ, n ∉ B k) :
    |Metric.infDist x (blockSingletonSeq x₀ y B n : Set X) -
        Metric.infDist x (TopologicalSpace.NonemptyCloseds.singleton x₀ : Set X)| = 0 := by
  rw [blockSingletonSeq_of_forall_notMem hn, sub_self, abs_zero]

end BlockSingletonMetric

/-! ### Wijsman boundedness -/

section WijsmanBounded

variable {X : Type*} [PseudoMetricSpace X]

/-- Wijsman boundedness of a sequence $A : \mathbb{N} \to \mathrm{CL}(X)$: for every $x \in X$, the
sequence of distances $(d(x, A_n))_{n \ge 1}$ is bounded above. -/
def IsWijsmanBounded (A : ℕ → TopologicalSpace.NonemptyCloseds X) : Prop :=
  ∀ x : X, ∃ M : ℝ, ∀ n : ℕ, 1 ≤ n → Metric.infDist x (A n : Set X) ≤ M

/-- Definitional unfolding of `IsWijsmanBounded`. -/
theorem isWijsmanBounded_def (A : ℕ → TopologicalSpace.NonemptyCloseds X) :
    IsWijsmanBounded A =
      ∀ x : X, ∃ M : ℝ, ∀ n : ℕ, 1 ≤ n → Metric.infDist x (A n : Set X) ≤ M :=
  rfl

@[simp, grind =]
theorem isWijsmanBounded_iff {A : ℕ → TopologicalSpace.NonemptyCloseds X} :
    IsWijsmanBounded A ↔
      ∀ x : X, ∃ M : ℝ, ∀ n : ℕ, 1 ≤ n → Metric.infDist x (A n : Set X) ≤ M :=
  Iff.rfl

/-- `IsWijsmanBounded A` is equivalent to uniform upper boundedness over all $n \in \mathbb{N}$
(including $n = 0$, since $A_0$ is nonempty and $d(x, A_0)$ is finite). -/
theorem isWijsmanBounded_iff_forall_nat {A : ℕ → TopologicalSpace.NonemptyCloseds X} :
    IsWijsmanBounded A ↔ ∀ x : X, ∃ M : ℝ, ∀ n : ℕ, Metric.infDist x (A n : Set X) ≤ M := by
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨M, hM⟩ := h x
    refine ⟨max M (Metric.infDist x (A 0 : Set X)), fun n ↦ ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact le_max_right _ _
    · exact (hM n hn).trans (le_max_left _ _)
  · obtain ⟨M, hM⟩ := h x
    exact ⟨M, fun n _ ↦ hM n⟩

/-- `IsWijsmanBounded A` holds if and only if for every $x \in X$ the full range
$\{d(x, A_n) \mid n \in \mathbb{N}\}$ is metrically bounded in $\mathbb{R}$. -/
theorem isWijsmanBounded_iff_isBounded_range {A : ℕ → TopologicalSpace.NonemptyCloseds X} :
    IsWijsmanBounded A ↔
      ∀ x : X, Bornology.IsBounded (Set.range fun n : ℕ ↦ Metric.infDist x (A n : Set X)) := by
  rw [isWijsmanBounded_iff_forall_nat]
  refine forall_congr' fun x ↦ ⟨?_, ?_⟩
  · rintro ⟨M, hM⟩
    refine (Metric.isBounded_Icc 0 (max M 0)).subset ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨Metric.infDist_nonneg, (hM n).trans (le_max_left _ _)⟩
  · intro hb
    obtain ⟨M, hM⟩ := hb.subset_closedBall 0
    refine ⟨M, fun n ↦ ?_⟩
    have hn : Metric.infDist x (A n : Set X) ∈ Metric.closedBall (0 : ℝ) M :=
      hM (Set.mem_range_self n)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hn
    exact hn

/-- Boundedness of $(d(x_0, A_n))_{n \ge 1}$ at a single point $x_0 \in X$ implies Wijsman
boundedness of $A$ at every point $x \in X$ by the triangle inequality. -/
theorem isWijsmanBounded_of_exists {A : ℕ → TopologicalSpace.NonemptyCloseds X} {x₀ : X} {M : ℝ}
    (hM : ∀ n : ℕ, 1 ≤ n → Metric.infDist x₀ (A n : Set X) ≤ M) : IsWijsmanBounded A := by
  intro x
  refine ⟨M + dist x x₀, fun n hn ↦ ?_⟩
  linarith [infDist_le_infDist_add_dist (A n) x x₀, hM n hn]

/-- Over a nonempty pseudometric space $X$, `IsWijsmanBounded A` holds if and only if there exists
some point $x_0 \in X$ for which $(d(x_0, A_n))_{n \ge 1}$ is bounded above. -/
theorem isWijsmanBounded_iff_exists [Nonempty X] {A : ℕ → TopologicalSpace.NonemptyCloseds X} :
    IsWijsmanBounded A ↔
      ∃ x₀ : X, ∃ M : ℝ, ∀ n : ℕ, 1 ≤ n → Metric.infDist x₀ (A n : Set X) ≤ M := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    exact ⟨x₀, h x₀⟩
  · rintro ⟨x₀, M, hM⟩
    exact isWijsmanBounded_of_exists hM

/-- Every classically Wijsman convergent sequence in $\mathrm{CL}(X)$ is Wijsman bounded. -/
theorem IsWijsmanConv.isWijsmanBounded {A : ℕ → TopologicalSpace.NonemptyCloseds X}
    {L : TopologicalSpace.NonemptyCloseds X} (h : IsWijsmanConv A L) : IsWijsmanBounded A :=
  isWijsmanBounded_iff_isBounded_range.mpr fun x ↦ Metric.isBounded_range_of_tendsto _ (h x)

/-- Every constant sequence in $\mathrm{CL}(X)$ is Wijsman bounded. -/
theorem isWijsmanBounded_const (L : TopologicalSpace.NonemptyCloseds X) :
    IsWijsmanBounded (fun _ ↦ L) :=
  (isWijsmanConv_const L).isWijsmanBounded

end WijsmanBounded

section WijsmanBoundedCounterexample

/-- The constant sequence $A_n = \mathbb{R}$ (`⊤ : NonemptyCloseds ℝ`) is Wijsman bounded since
$d(x, \mathbb{R}) = 0$ for every $x \in \mathbb{R}$. -/
theorem isWijsmanBounded_const_top_real :
    IsWijsmanBounded (fun _ : ℕ ↦ (⊤ : TopologicalSpace.NonemptyCloseds ℝ)) :=
  isWijsmanBounded_const ⊤

/-- The underlying closed subset $\mathbb{R}$ (`⊤ : NonemptyCloseds ℝ`) is not metrically bounded
in $\mathbb{R}$, witnessing that Wijsman boundedness of $(A_n)_n$ does not imply metric boundedness
of the individual sets $A_n$. -/
theorem not_isBounded_top_real :
    ¬ Bornology.IsBounded (((⊤ : TopologicalSpace.NonemptyCloseds ℝ) : Set ℝ)) := by
  intro hb
  obtain ⟨M, hM⟩ := hb.subset_closedBall 0
  have hmem : |M| + 1 ∈ Metric.closedBall (0 : ℝ) M :=
    hM (by simp : |M| + 1 ∈ ((⊤ : TopologicalSpace.NonemptyCloseds ℝ) : Set ℝ))
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero,
    abs_of_pos (by positivity : 0 < |M| + 1)] at hmem
  linarith [le_abs_self M]

end WijsmanBoundedCounterexample

/-! ### 3. Non-isolated point sequence extraction and concrete metric witnesses -/

section AccPtExtraction

private lemma exists_dist_pos_lt_of_accPt {X : Type*} [MetricSpace X] {x₀ : X}
    (hx₀ : AccPt x₀ (Filter.principal Set.univ)) {r : ℝ} (hr : 0 < r) :
    ∃ z : X, 0 < dist x₀ z ∧ dist x₀ z < r := by
  have hmem : Metric.ball x₀ r ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ hr
  obtain ⟨z, ⟨hz_ball, _⟩, hz_ne⟩ := (accPt_iff_nhds.mp hx₀) (Metric.ball x₀ r) hmem
  refine ⟨z, dist_pos.mpr (Ne.symm hz_ne), ?_⟩
  rw [dist_comm]
  exact Metric.mem_ball.mp hz_ball

/-- Around every accumulation point $x_0$ of a metric space $X$, there exists a sequence
$y : \mathbb{N} \to X$ whose distances $d(x_0, y_k)$ are strictly positive, strictly decreasing,
and converge to $0$. -/
theorem exists_seq_dist_pos_strictAnti_tendsto_zero {X : Type*} [MetricSpace X] {x₀ : X}
    (hx₀ : AccPt x₀ (Filter.principal Set.univ)) :
    ∃ y : ℕ → X, (∀ k : ℕ, 0 < dist x₀ (y k)) ∧
      StrictAnti (fun k : ℕ ↦ dist x₀ (y k)) ∧
      Filter.Tendsto (fun k : ℕ ↦ dist x₀ (y k)) Filter.atTop (𝓝 0) := by
  let step : ∀ (k : ℕ) (u : {z : X // 0 < dist x₀ z}),
      {z : X // 0 < dist x₀ z ∧ dist x₀ z < min (dist x₀ u.1) (1 / (k + 2 : ℝ))} :=
    fun k u ↦ by
      have hr : 0 < min (dist x₀ u.1) (1 / (k + 2 : ℝ)) :=
        lt_min u.2 (by positivity)
      exact Classical.indefiniteDescription _ (exists_dist_pos_lt_of_accPt hx₀ hr)
  let u0 : {z : X // 0 < dist x₀ z ∧ dist x₀ z < 1} :=
    Classical.indefiniteDescription _ (exists_dist_pos_lt_of_accPt hx₀ zero_lt_one)
  let seq : ℕ → {z : X // 0 < dist x₀ z} :=
    Nat.rec ⟨u0.1, u0.2.1⟩ fun k uk ↦ ⟨(step k uk).1, (step k uk).2.1⟩
  let y : ℕ → X := fun k ↦ (seq k).1
  have hpos : ∀ k : ℕ, 0 < dist x₀ (y k) := fun k ↦ (seq k).2
  have hstep : ∀ k : ℕ,
      dist x₀ (y (k + 1)) < min (dist x₀ (y k)) (1 / (k + 2 : ℝ)) :=
    fun k ↦ (step k (seq k)).2.2
  have hanti : StrictAnti (fun k : ℕ ↦ dist x₀ (y k)) :=
    strictAnti_nat_of_succ_lt fun k ↦ (hstep k).trans_le (min_le_left _ _)
  have hbound : ∀ k : ℕ, dist x₀ (y k) ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    rcases k with _ | k
    · change dist x₀ u0.1 ≤ 1 / ((0 : ℕ) + 1 : ℝ)
      simpa using u0.2.2.le
    · have hk : dist x₀ (y (k + 1)) ≤ 1 / ((k : ℝ) + 2) :=
        (hstep k).le.trans (min_le_right _ _)
      have heq : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by
        push_cast
        ring
      rwa [heq]
  have htend : Filter.Tendsto (fun k : ℕ ↦ dist x₀ (y k)) Filter.atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ dist_nonneg) hbound
  exact ⟨y, hpos, hanti, htend⟩

/-- In every nontrivial real normed vector space $E$, the origin $0 \in E$ is a non-isolated
accumulation point of $E$. -/
theorem accPt_zero_of_normedSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] : AccPt (0 : E) (Filter.principal Set.univ) := by
  rw [accPt_iff_nhds]
  intro U hU
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have ht_pos : 0 < r / (2 * ‖v‖) := div_pos hr (mul_pos zero_lt_two hv_pos)
  let w : E := (r / (2 * ‖v‖)) • v
  have hw_norm : ‖w‖ = r / 2 := by
    change ‖(r / (2 * ‖v‖)) • v‖ = r / 2
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
    field_simp [hv_pos.ne']
  have hw_ball : w ∈ Metric.ball (0 : E) r := by
    rw [Metric.mem_ball, dist_zero_right, hw_norm]
    linarith
  have hw_ne : w ≠ 0 := by
    intro hw0
    rw [hw0, norm_zero] at hw_norm
    linarith
  exact ⟨w, ⟨hball hw_ball, Set.mem_univ w⟩, hw_ne⟩

/-- $0 \in \mathbb{R}$ is an accumulation point of $\mathbb{R}$. -/
theorem accPt_zero_real : AccPt (0 : ℝ) (Filter.principal Set.univ) :=
  accPt_zero_of_normedSpace

/-- $0 \in \mathbb{C}$ is an accumulation point of $\mathbb{C}$. -/
theorem accPt_zero_complex : AccPt (0 : ℂ) (Filter.principal Set.univ) :=
  accPt_zero_of_normedSpace

end AccPtExtraction

/-! ### Discrete nontrivial metric space witness `TwoPointReal` -/

section TwoPointReal

/-- The two-point discrete Euclidean subspace $\{0, 1\} \subseteq \mathbb{R}$. -/
abbrev TwoPointReal : Type := ({(0 : ℝ), (1 : ℝ)} : Set ℝ)

/-- The point $0$ in `TwoPointReal`. -/
def twoPointZero : TwoPointReal := ⟨0, by simp⟩

/-- Definitional unfolding of `twoPointZero`. -/
theorem twoPointZero_def : twoPointZero = ⟨0, by simp⟩ := rfl

@[simp, grind =]
theorem coe_twoPointZero : (twoPointZero : ℝ) = 0 := rfl

/-- The point $1$ in `TwoPointReal`. -/
def twoPointOne : TwoPointReal := ⟨1, by simp⟩

/-- Definitional unfolding of `twoPointOne`. -/
theorem twoPointOne_def : twoPointOne = ⟨1, by simp⟩ := rfl

@[simp, grind =]
theorem coe_twoPointOne : (twoPointOne : ℝ) = 1 := rfl

/-- The points `twoPointZero` and `twoPointOne` in `TwoPointReal` are distinct. -/
theorem twoPointZero_ne_twoPointOne : twoPointZero ≠ twoPointOne := by
  intro h
  have hval : (twoPointZero : ℝ) = (twoPointOne : ℝ) := congr_arg Subtype.val h
  norm_num at hval

/-- `TwoPointReal` is a nontrivial metric space (`0 ≠ 1`). -/
instance instNontrivialTwoPointReal : Nontrivial TwoPointReal :=
  ⟨⟨twoPointZero, twoPointOne, twoPointZero_ne_twoPointOne⟩⟩

/-- Every element of `TwoPointReal` is either `twoPointZero` or `twoPointOne`. -/
theorem eq_twoPointZero_or_twoPointOne (x : TwoPointReal) :
    x = twoPointZero ∨ x = twoPointOne := by
  rcases x with ⟨v, hv⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

@[simp]
theorem dist_twoPointZero_twoPointOne : dist twoPointZero twoPointOne = 1 := by
  change dist (0 : ℝ) (1 : ℝ) = 1
  norm_num [Real.dist_eq]

@[simp]
theorem dist_twoPointOne_twoPointZero : dist twoPointOne twoPointZero = 1 := by
  rw [dist_comm, dist_twoPointZero_twoPointOne]

/-- Every pairwise distance in `TwoPointReal` is either $0$ or $1$. -/
theorem dist_twoPointReal_eq_zero_or_one (x y : TwoPointReal) :
    dist x y = 0 ∨ dist x y = 1 := by
  rcases eq_twoPointZero_or_twoPointOne x with rfl | rfl <;>
    rcases eq_twoPointZero_or_twoPointOne y with rfl | rfl
  · exact Or.inl (dist_self _)
  · exact Or.inr dist_twoPointZero_twoPointOne
  · exact Or.inr dist_twoPointOne_twoPointZero
  · exact Or.inl (dist_self _)

/-- Every point-to-set distance $d(x, A)$ on `TwoPointReal` for $A \in \mathrm{CL}(\{0, 1\})$ is
either $0$ or $1$. -/
theorem infDist_twoPointReal_eq_zero_or_one
    (A : TopologicalSpace.NonemptyCloseds TwoPointReal) (x : TwoPointReal) :
    Metric.infDist x (A : Set TwoPointReal) = 0 ∨
      Metric.infDist x (A : Set TwoPointReal) = 1 := by
  by_cases hx : x ∈ A
  · exact Or.inl (infDist_zero_of_mem hx)
  · right
    obtain ⟨a, ha⟩ := A.nonempty
    have hdist_one : ∀ b ∈ A, dist x b = 1 := by
      intro b hb
      rcases dist_twoPointReal_eq_zero_or_one x b with h0 | h1
      · exfalso
        exact hx (dist_eq_zero.mp h0 ▸ hb)
      · exact h1
    refine le_antisymm ?_ ?_
    · exact (infDist_le_dist_of_mem ha).trans_eq (hdist_one a ha)
    · rw [le_infDist_iff]
      intro b hb
      exact (hdist_one b hb).ge

/-- On `TwoPointReal`, every absolute difference of point-to-set distances
$|d(x, A) - d(x, B)|$ for $A, B \in \mathrm{CL}(\{0, 1\})$ is either $0$ or $1$. -/
theorem abs_infDist_sub_infDist_twoPointReal_eq_zero_or_one
    (A B : TopologicalSpace.NonemptyCloseds TwoPointReal) (x : TwoPointReal) :
    |Metric.infDist x (A : Set TwoPointReal) - Metric.infDist x (B : Set TwoPointReal)| = 0 ∨
      |Metric.infDist x (A : Set TwoPointReal) - Metric.infDist x (B : Set TwoPointReal)| = 1 := by
  rcases infDist_twoPointReal_eq_zero_or_one A x with hA | hA <;>
    rcases infDist_twoPointReal_eq_zero_or_one B x with hB | hB <;>
    rw [hA, hB] <;> norm_num

/-- Every point of `TwoPointReal` is isolated (`¬ AccPt x (Filter.principal Set.univ)`). -/
theorem not_accPt_twoPointReal (x : TwoPointReal) :
    ¬ AccPt x (Filter.principal Set.univ) := by
  intro hx
  obtain ⟨z, hz_pos, hz_lt⟩ := exists_dist_pos_lt_of_accPt hx zero_lt_one
  rcases dist_twoPointReal_eq_zero_or_one x z with h0 | h1 <;> linarith

end TwoPointReal

end Papers.arxiv_2307_02221
