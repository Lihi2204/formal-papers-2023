module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Espuny Díaz, Lyuben Lichev, Dieter
   Mitsche, Alexandra Wesolek, "Sharp threshold for embedding balanced spanning trees in random
   geometric graphs", arXiv:2303.14229, https://arxiv.org/abs/2303.14229, DOI:
   https://doi.org/10.1002/jgt.23106. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.BalancedTree
public import PaperLib.Probability.EmpiricalProcess.UniformCubeDiscrepancy
public import PaperLib.Probability.StochasticGeometry.RandomGeometricGraph
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Basic Definitions: Balanced M-Trees, Random Geometric Graph Sequences, and Sharp Thresholds

Shared definitions and core API lemmas for the formalization of *Sharp threshold for embedding
balanced spanning trees in random geometric graphs* (`arXiv:2303.14229`), built on canonical
`SimpleGraph.balancedTree`, `SimpleGraph.geometricGraph`, `ProbabilityTheory.uniformCubeMeasure`,
and `ProbabilityTheory.uniformCubeSeqMeasure` carriers.

## Main declarations

- `isBalancedMTreeVec`, `IsBalancedMTree`, `balancedTreeOrder`, `constBranchVec`,
  `degreeBoundedBranchVec`: balanced $M$-trees, level-sum bounds, and tree diameter bounds.
- `toEucl`, `unitCubeEucl`, `geomGraphOn`, `rggPointSet`, `rggSeqGraph`, `rggSamplePointSet`,
  `rggSampleGraph`: Euclidean unit cube `[0, 1]^d`, geometric graphs on finite point sets, and
  distributional equivalence between the random geometric graph sequence and independent samples.
- `rStar`, `IsLittleOHDivLog`, `IsBalancedTreeThreshold`: sharp threshold predicate and
  asymptotic growth conditions.

## Source correspondence

- `main.tex` (Section 1.1 `Thresholds in random geometric graphs`,
  Section 1.3 `Main results`, Section 3 `Balanced trees in random geometric graphs`, Section 4.4
  `Bounded-degree trees`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal Topology

namespace Papers.arxiv_2303_14229

/-! ### 1. Balanced M-Trees, Order Bounds, and Diameter -/

section BalancedTrees

/-- Branching vector condition for a balanced $M$-tree of height $h$: every branching factor
lies in $\{2, \ldots, M\}$. -/
def isBalancedMTreeVec {h : ℕ} (M : ℕ) (c : Fin h → ℕ+) : Prop :=
  ∀ i : Fin h, 2 ≤ (c i : ℕ) ∧ (c i : ℕ) ≤ M

/-- Definitional unfolding of `isBalancedMTreeVec`. -/
theorem isBalancedMTreeVec_def {h : ℕ} (M : ℕ) (c : Fin h → ℕ+) :
    isBalancedMTreeVec M c = ∀ i : Fin h, 2 ≤ (c i : ℕ) ∧ (c i : ℕ) ≤ M := by rfl

@[simp]
theorem isBalancedMTreeVec_iff {h : ℕ} (M : ℕ) (c : Fin h → ℕ+) :
    isBalancedMTreeVec M c ↔ ∀ i : Fin h, 2 ≤ (c i : ℕ) ∧ (c i : ℕ) ≤ M := by rfl

/-- A rooted tree `(T, hT, o)` is a **balanced $M$-tree of height $h$** if it is balanced over
some branching vector `c : Fin h → ℕ+` with `2 ≤ c i ≤ M` for all `i`. -/
def IsBalancedMTree {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (o : V)
    (M h : ℕ) : Prop :=
  ∃ c : Fin h → ℕ+, isBalancedMTreeVec M c ∧ hT.IsBalancedTree o h c

/-- Definitional unfolding of `IsBalancedMTree`. -/
theorem isBalancedMTree_def {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (o : V)
    (M h : ℕ) :
    IsBalancedMTree T hT o M h =
      ∃ c : Fin h → ℕ+, isBalancedMTreeVec M c ∧ hT.IsBalancedTree o h c := by rfl

@[simp]
theorem isBalancedMTree_iff {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (o : V)
    (M h : ℕ) :
    IsBalancedMTree T hT o M h ↔
      ∃ c : Fin h → ℕ+, isBalancedMTreeVec M c ∧ hT.IsBalancedTree o h c := by rfl

/-- Total number of vertices $|T|$ of the canonical balanced tree over `c : Fin h → ℕ+`. -/
def balancedTreeOrder (h : ℕ) (c : Fin h → ℕ+) : ℕ :=
  Fintype.card (BalancedTreeVertex h c)

/-- Definitional unfolding of `balancedTreeOrder`. -/
theorem balancedTreeOrder_def (h : ℕ) (c : Fin h → ℕ+) :
    balancedTreeOrder h c = Fintype.card (BalancedTreeVertex h c) := by rfl

/-- Exact level-sum formula $|T| = \sum_{i=0}^h |V_i|$. -/
theorem balancedTreeOrder_eq_sum_range (h : ℕ) (c : Fin h → ℕ+) :
    balancedTreeOrder h c = ∑ i ∈ Finset.range (h + 1), levelCard h c i := by
  rw [balancedTreeOrder_def, card_balancedTreeVertex_eq_sum_range]

/-- Every level $i \le h$ of a balanced tree with $s_j \ge 2$ satisfies $|V_i| \ge 2^i$. -/
theorem levelCard_ge_two_pow {h : ℕ} {c : Fin h → ℕ+} (hc : ∀ i : Fin h, 2 ≤ (c i : ℕ))
    {i : ℕ} (hi : i ≤ h) : 2 ^ i ≤ levelCard h c i := by
  induction i with
  | zero => simp
  | succ k ih =>
    have hk : k < h := Nat.lt_of_succ_le hi
    rw [pow_succ, levelCard_succ_of_lt hk]
    exact Nat.mul_le_mul (ih hk.le) (hc ⟨k, hk⟩)

/-- Growth step for level sizes: $2^a |V_i| \le |V_{i+a}|$ whenever $i + a \le h$ and all
branching factors are at least $2$. -/
theorem two_pow_mul_levelCard_le {h : ℕ} {c : Fin h → ℕ+} (hc : ∀ i : Fin h, 2 ≤ (c i : ℕ))
    {i a : ℕ} (hia : i + a ≤ h) : 2 ^ a * levelCard h c i ≤ levelCard h c (i + a) := by
  induction a with
  | zero => simp
  | succ b ih =>
    have hlt : i + b < h := by omega
    rw [show i + (b + 1) = (i + b) + 1 by ring, levelCard_succ_of_lt hlt, pow_succ', mul_assoc]
    calc
      2 * (2 ^ b * levelCard h c i) ≤ 2 * levelCard h c (i + b) :=
        Nat.mul_le_mul_left 2 (ih (by omega))
      _ ≤ levelCard h c (i + b) * (c ⟨i + b, hlt⟩ : ℕ) := by
        rw [mul_comm]
        exact Nat.mul_le_mul_left _ (hc ⟨i + b, hlt⟩)

/-- Every balanced tree with branching factors $\ge 2$ satisfies $|T| \ge 2^{h+1} - 1$. -/
theorem balancedTreeOrder_ge_two_pow_sub_one {h : ℕ} {c : Fin h → ℕ+}
    (hc : ∀ i : Fin h, 2 ≤ (c i : ℕ)) :
    2 ^ (h + 1) - 1 ≤ balancedTreeOrder h c := by
  rw [balancedTreeOrder_eq_sum_range]
  have hsum : ∑ i ∈ Finset.range (h + 1), 2 ^ i ≤ ∑ i ∈ Finset.range (h + 1), levelCard h c i :=
    Finset.sum_le_sum fun i hi ↦
      levelCard_ge_two_pow hc (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  suffices hgeom : ∑ i ∈ Finset.range (h + 1), 2 ^ i = 2 ^ (h + 1) - 1 from hgeom ▸ hsum
  clear c hc hsum
  induction h with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hpow : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    omega

/-- In particular, $|T| \ge 2^h$ whenever all branching factors are at least $2$. -/
theorem balancedTreeOrder_ge_two_pow {h : ℕ} {c : Fin h → ℕ+}
    (hc : ∀ i : Fin h, 2 ≤ (c i : ℕ)) : 2 ^ h ≤ balancedTreeOrder h c := by
  have h1 := balancedTreeOrder_ge_two_pow_sub_one hc
  have h2 : 2 ^ h ≤ 2 ^ (h + 1) - 1 := by
    have hp : 1 ≤ 2 ^ h := Nat.one_le_two_pow
    rw [pow_succ]; omega
  exact h2.trans h1

/-- First inequality of `(equa:nbvertices)` in natural-number form: for $k \le h$,
$2^{h - k} \sum_{i=0}^k |V_i| \le |T|$. -/
theorem two_pow_mul_sum_levelCard_le {h : ℕ} {c : Fin h → ℕ+}
    (hc : ∀ i : Fin h, 2 ≤ (c i : ℕ)) {k : ℕ} (hk : k ≤ h) :
    2 ^ (h - k) * ∑ i ∈ Finset.range (k + 1), levelCard h c i ≤ balancedTreeOrder h c := by
  rw [Finset.mul_sum, balancedTreeOrder_eq_sum_range]
  have hterm : ∑ i ∈ Finset.range (k + 1), 2 ^ (h - k) * levelCard h c i ≤
      ∑ i ∈ Finset.range (k + 1), levelCard h c (i + (h - k)) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact two_pow_mul_levelCard_le hc (by omega)
  refine hterm.trans ?_
  have hshift : ∑ i ∈ Finset.range (k + 1), levelCard h c (i + (h - k)) =
      ∑ j ∈ (Finset.range (k + 1)).image (· + (h - k)), levelCard h c j := by
    rw [Finset.sum_image]
    intro a _ b _ hab
    exact Nat.add_right_cancel hab
  rw [hshift]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ Nat.zero_le _)
  intro j hj
  rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
  rw [Finset.mem_range] at hi ⊢
  omega

/-- Real-valued form of the prefix layer bound:
$\sum_{i=0}^k |V_i| \le 2^{-(h - k)} |T|$ for $k \le h$. -/
theorem sum_levelCard_le_two_rpow_neg_mul {h : ℕ} {c : Fin h → ℕ+}
    (hc : ∀ i : Fin h, 2 ≤ (c i : ℕ)) {k : ℕ} (hk : k ≤ h) :
    (∑ i ∈ Finset.range (k + 1), (levelCard h c i : ℝ)) ≤
      (2 : ℝ) ^ (-(h - k : ℤ)) * (balancedTreeOrder h c : ℝ) := by
  have hnat : ((2 : ℝ) ^ (h - k : ℕ)) *
      ∑ i ∈ Finset.range (k + 1), (levelCard h c i : ℝ) ≤ (balancedTreeOrder h c : ℝ) := by
    exact_mod_cast two_pow_mul_sum_levelCard_le hc hk
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (h - k : ℕ) := by positivity
  rw [← Int.ofNat_sub hk, zpow_neg, zpow_natCast, inv_mul_eq_div, le_div_iff₀ hpos]
  linarith

/-- Any balanced tree of height $h$ has graph distance at most $2h$ between any pair of
vertices. -/
theorem isTree_dist_le_two_mul_of_isBalancedTree {V : Type*} {T : SimpleGraph V}
    {hT : T.IsTree} {o : V} {h : ℕ} {c : Fin h → ℕ+} (hbal : hT.IsBalancedTree o h c)
    (u v : V) : T.dist u v ≤ 2 * h := by
  have hu : T.dist u o ≤ h := by
    rw [dist_comm, ← vertexLength_def]
    exact hbal.1 u
  have hv : T.dist o v ≤ h := by
    rw [← vertexLength_def]
    exact hbal.1 v
  have htri : T.dist u v ≤ T.dist u o + T.dist o v :=
    hT.connected.dist_triangle
  omega

/-- In the canonical balanced tree `balancedTree h c`, every pair of vertices has graph
distance at most $2h$. -/
theorem balancedTree_dist_le (h : ℕ) (c : Fin h → ℕ+) (u v : BalancedTreeVertex h c) :
    (balancedTree h c).dist u v ≤ 2 * h :=
  isTree_dist_le_two_mul_of_isBalancedTree (IsTree.isBalancedTree_balancedTree h c) u v

/-- Constant branching vector $(s, \dots, s)$ of length $h$ for balanced $s$-ary trees. -/
def constBranchVec (h s : ℕ) (hs : 0 < s) : Fin h → ℕ+ :=
  fun _ ↦ ⟨s, hs⟩

/-- Definitional unfolding of `constBranchVec`. -/
theorem constBranchVec_def (h s : ℕ) (hs : 0 < s) :
    constBranchVec h s hs = fun _ ↦ ⟨s, hs⟩ := by rfl

@[simp]
theorem constBranchVec_apply (h s : ℕ) (hs : 0 < s) (i : Fin h) :
    (constBranchVec h s hs i : ℕ) = s := by rfl

/-- `constBranchVec h s hs` is an $M$-tree branching vector when $2 \le s \le M$. -/
theorem isBalancedMTreeVec_constBranchVec (h s M : ℕ) (hs : 2 ≤ s) (hsM : s ≤ M) :
    isBalancedMTreeVec M (constBranchVec h s (by omega)) :=
  fun _ ↦ ⟨hs, hsM⟩

/-- Level sizes of the balanced $s$-ary tree equal $s^i$ for $i \le h$. -/
theorem levelCard_constBranchVec (h s : ℕ) (hs : 0 < s) {i : ℕ} (hi : i ≤ h) :
    levelCard h (constBranchVec h s hs) i = s ^ i := by
  induction i with
  | zero => simp
  | succ k ih =>
    have hk : k < h := Nat.lt_of_succ_le hi
    rw [levelCard_succ_of_lt hk, ih hk.le, constBranchVec_apply, pow_succ]

/-- The balanced $s$-ary tree of height $h$ has $\sum_{i=0}^h s^i$ vertices. -/
theorem balancedTreeOrder_constBranchVec (h s : ℕ) (hs : 0 < s) :
    balancedTreeOrder h (constBranchVec h s hs) = ∑ i ∈ Finset.range (h + 1), s ^ i := by
  rw [balancedTreeOrder_eq_sum_range]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  exact levelCard_constBranchVec h s hs (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

/-- Branching vector $(s, s-1, \dots, s-1)$ of length $h$ for the bounded-degree tree
$T_h^s$ (`s ≥ 3`). -/
def degreeBoundedBranchVec (h s : ℕ) (hs : 2 ≤ s) : Fin h → ℕ+ :=
  fun i ↦ if i.val = 0 then ⟨s, by omega⟩ else ⟨s - 1, by omega⟩

/-- Definitional unfolding of `degreeBoundedBranchVec`. -/
theorem degreeBoundedBranchVec_def (h s : ℕ) (hs : 2 ≤ s) :
    degreeBoundedBranchVec h s hs =
      fun i ↦ if i.val = 0 then ⟨s, by omega⟩ else ⟨s - 1, by omega⟩ := by rfl

@[simp]
theorem degreeBoundedBranchVec_zero {h s : ℕ} (hs : 2 ≤ s) (hh : 0 < h) :
    (degreeBoundedBranchVec h s hs ⟨0, hh⟩ : ℕ) = s := by
  rw [degreeBoundedBranchVec_def]
  simp

@[simp]
theorem degreeBoundedBranchVec_pos {h s : ℕ} (hs : 2 ≤ s) {i : Fin h} (hi : 0 < i.val) :
    (degreeBoundedBranchVec h s hs i : ℕ) = s - 1 := by
  rw [degreeBoundedBranchVec_def]
  simp [Nat.ne_of_gt hi]

/-- For $s \ge 3$, `degreeBoundedBranchVec h s` is a balanced $s$-tree branching vector. -/
theorem isBalancedMTreeVec_degreeBoundedBranchVec (h s : ℕ) (hs : 3 ≤ s) :
    isBalancedMTreeVec s (degreeBoundedBranchVec h s (by omega)) := by
  intro i
  rcases Nat.eq_zero_or_pos i.val with hi | hi
  · have h0 : 0 < h := by have := i.isLt; omega
    have hidx : i = ⟨0, h0⟩ := Fin.ext hi
    subst hidx
    rw [degreeBoundedBranchVec_zero (by omega) h0]
    omega
  · rw [degreeBoundedBranchVec_pos (by omega) hi]
    omega

/-- Level sizes of $T_h^s$: $1$ at level $0$ and $s (s-1)^k$ at level $k + 1 \le h$. -/
theorem levelCard_degreeBoundedBranchVec_succ {h s : ℕ} (hs : 2 ≤ s) {k : ℕ}
    (hk : k < h) :
    levelCard h (degreeBoundedBranchVec h s hs) (k + 1) = s * (s - 1) ^ k := by
  induction k with
  | zero =>
    rw [levelCard_succ_of_lt hk, levelCard_zero, one_mul, degreeBoundedBranchVec_zero,
      pow_zero, mul_one]
  | succ m ih =>
    rw [levelCard_succ_of_lt hk, ih (Nat.lt_of_succ_lt hk),
      degreeBoundedBranchVec_pos hs (Nat.succ_pos m), pow_succ, mul_assoc]

/-- Exact vertex count of $T_h^s$ for $s \ge 2$:
$|T_h^s| = 1 + s \sum_{k=0}^{h-1} (s - 1)^k$. -/
theorem balancedTreeOrder_degreeBoundedBranchVec (h : ℕ) {s : ℕ} (hs : 2 ≤ s) :
    balancedTreeOrder h (degreeBoundedBranchVec h s hs) =
      1 + s * ∑ k ∈ Finset.range h, (s - 1) ^ k := by
  rw [balancedTreeOrder_eq_sum_range, Finset.sum_range_succ', levelCard_zero, add_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  exact levelCard_degreeBoundedBranchVec_succ hs (Finset.mem_range.mp hk)

end BalancedTrees

/-! ### 2. Euclidean Unit Cube and Random Geometric Graph Sequences -/

section GeometricGraphModel

noncomputable section

/-- Canonical embedding of `Fin d → ℝ` into `EuclideanSpace ℝ (Fin d)`. -/
def toEucl {d : ℕ} (x : Fin d → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 x

/-- Definitional unfolding of `toEucl`. -/
theorem toEucl_def {d : ℕ} (x : Fin d → ℝ) : toEucl x = WithLp.toLp 2 x := by rfl

@[simp]
theorem toEucl_apply {d : ℕ} (x : Fin d → ℝ) (i : Fin d) : toEucl x i = x i := by rfl

/-- `toEucl` is injective. -/
theorem toEucl_injective (d : ℕ) : Function.Injective (toEucl (d := d)) := by
  intro x y h
  ext i
  exact congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) h

/-- `toEucl` is Borel measurable. -/
theorem measurable_toEucl (d : ℕ) : Measurable (toEucl (d := d)) := by
  change Measurable (MeasurableEquiv.toLp 2 (Fin d → ℝ))
  exact (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable

/-- The closed unit cube $[0, 1]^d$ in `EuclideanSpace ℝ (Fin d)`. -/
def unitCubeEucl (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional unfolding of `unitCubeEucl`. -/
theorem unitCubeEucl_def (d : ℕ) :
    unitCubeEucl d =
      {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1} := by
  rfl

@[simp]
theorem mem_unitCubeEucl_iff {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ unitCubeEucl d ↔ ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [unitCubeEucl_def]; rfl

theorem toEucl_mem_unitCubeEucl_iff {d : ℕ} (x : Fin d → ℝ) :
    toEucl x ∈ unitCubeEucl d ↔ x ∈ Set.Icc (0 : Fin d → ℝ) 1 := by
  simp only [mem_unitCubeEucl_iff, toEucl_apply, Set.mem_Icc, Pi.le_def, Pi.zero_apply,
    Pi.one_apply]
  exact ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩, fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩⟩

/-- The geometric graph $G(\mathcal{X}, r, d)$ on a finite point set
$\mathcal{X} \subseteq \mathbb{R}^d$ at threshold $r$. -/
def geomGraphOn {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    SimpleGraph ↥(X : Set (EuclideanSpace ℝ (Fin d))) :=
  SimpleGraph.geometricGraph Subtype.val r

/-- Definitional unfolding of `geomGraphOn`. -/
theorem geomGraphOn_def {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    geomGraphOn X r = SimpleGraph.geometricGraph Subtype.val r := by rfl

@[simp]
theorem geomGraphOn_adj {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    (u v : ↥(X : Set (EuclideanSpace ℝ (Fin d)))) :
    (geomGraphOn X r).Adj u v ↔ u ≠ v ∧ dist u.1 v.1 ≤ r := by
  rw [geomGraphOn_def]
  exact SimpleGraph.geometricGraph_adj Subtype.val r u v

/-- Monotonicity of `geomGraphOn X r` in the radius `r`. -/
theorem geomGraphOn_mono {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d))) {r₁ r₂ : ℝ}
    (hr : r₁ ≤ r₂) : geomGraphOn X r₁ ≤ geomGraphOn X r₂ := by
  rw [geomGraphOn_def, geomGraphOn_def]
  exact SimpleGraph.geometricGraph_mono Subtype.val hr

/-- Realization predicate for `geomGraphOn X r` when $0 < r$. -/
theorem isGeometricGraphRealization_geomGraphOn {d : ℕ}
    (X : Finset (EuclideanSpace ℝ (Fin d))) {r : ℝ} (hr : 0 < r) :
    (geomGraphOn X r).IsGeometricGraphRealization Subtype.val r :=
  (SimpleGraph.isGeometricGraphRealization_iff _ _ _).mpr ⟨hr, geomGraphOn_def X r⟩

/-- Finite point set $\{X_1, \ldots, X_n\}$ extracted from an infinite sequence
`ω : ℕ → Fin d → ℝ`. -/
def rggPointSet {d : ℕ} (n : ℕ) (ω : ℕ → Fin d → ℝ) :
    Finset (EuclideanSpace ℝ (Fin d)) :=
  (Finset.range n).image (fun i ↦ toEucl (ω i))

/-- Definitional unfolding of `rggPointSet`. -/
theorem rggPointSet_def {d : ℕ} (n : ℕ) (ω : ℕ → Fin d → ℝ) :
    rggPointSet n ω = (Finset.range n).image (fun i ↦ toEucl (ω i)) := by rfl

/-- The random geometric graph $G_n = G(\{X_1, \ldots, X_n\}, r, d)$ in the coupled
sequence $\widehat{\mathcal{G}}(r, d)$. -/
def rggSeqGraph {d : ℕ} (n : ℕ) (r : ℝ) (ω : ℕ → Fin d → ℝ) :
    SimpleGraph ↥(rggPointSet n ω : Set (EuclideanSpace ℝ (Fin d))) :=
  geomGraphOn (rggPointSet n ω) r

/-- Definitional unfolding of `rggSeqGraph`. -/
theorem rggSeqGraph_def {d : ℕ} (n : ℕ) (r : ℝ) (ω : ℕ → Fin d → ℝ) :
    rggSeqGraph n r ω = geomGraphOn (rggPointSet n ω) r := by rfl

@[simp]
theorem rggSeqGraph_adj {d : ℕ} (n : ℕ) (r : ℝ) (ω : ℕ → Fin d → ℝ)
    (u v : ↥(rggPointSet n ω : Set (EuclideanSpace ℝ (Fin d)))) :
    (rggSeqGraph n r ω).Adj u v ↔ u ≠ v ∧ dist u.1 v.1 ≤ r := by
  rw [rggSeqGraph_def, geomGraphOn_adj]

/-- Finite point set $\{X_1, \ldots, X_n\}$ for an $n$-tuple sample `Ψ : Fin n → Fin d → ℝ`. -/
def rggSamplePointSet {d n : ℕ} (Ψ : Fin n → Fin d → ℝ) :
    Finset (EuclideanSpace ℝ (Fin d)) :=
  Finset.univ.image (fun i ↦ toEucl (Ψ i))

/-- Definitional unfolding of `rggSamplePointSet`. -/
theorem rggSamplePointSet_def {d n : ℕ} (Ψ : Fin n → Fin d → ℝ) :
    rggSamplePointSet Ψ = Finset.univ.image (fun i ↦ toEucl (Ψ i)) := by rfl

/-- The random geometric graph $\mathcal{G}(n, r, d)$ from $n$ i.i.d. uniform points. -/
def rggSampleGraph {d n : ℕ} (r : ℝ) (Ψ : Fin n → Fin d → ℝ) :
    SimpleGraph ↥(rggSamplePointSet Ψ : Set (EuclideanSpace ℝ (Fin d))) :=
  geomGraphOn (rggSamplePointSet Ψ) r

/-- Definitional unfolding of `rggSampleGraph`. -/
theorem rggSampleGraph_def {d n : ℕ} (r : ℝ) (Ψ : Fin n → Fin d → ℝ) :
    rggSampleGraph r Ψ = geomGraphOn (rggSamplePointSet Ψ) r := by rfl

@[simp]
theorem rggSampleGraph_adj {d n : ℕ} (r : ℝ) (Ψ : Fin n → Fin d → ℝ)
    (u v : ↥(rggSamplePointSet Ψ : Set (EuclideanSpace ℝ (Fin d)))) :
    (rggSampleGraph r Ψ).Adj u v ↔ u ≠ v ∧ dist u.1 v.1 ≤ r := by
  rw [rggSampleGraph_def, geomGraphOn_adj]

/-- Monotonicity of `rggSeqGraph n r ω` in `r`. -/
theorem rggSeqGraph_mono {d : ℕ} (n : ℕ) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) (ω : ℕ → Fin d → ℝ) :
    rggSeqGraph n r₁ ω ≤ rggSeqGraph n r₂ ω := by
  rw [rggSeqGraph_def, rggSeqGraph_def]
  exact geomGraphOn_mono _ hr

/-- Monotonicity of `rggSampleGraph r Ψ` in `r`. -/
theorem rggSampleGraph_mono {d n : ℕ} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) (Ψ : Fin n → Fin d → ℝ) :
    rggSampleGraph r₁ Ψ ≤ rggSampleGraph r₂ Ψ := by
  rw [rggSampleGraph_def, rggSampleGraph_def]
  exact geomGraphOn_mono _ hr

/-- For any finite sample `Ψ : Fin n → Fin d → ℝ`, the point set of `fun k ↦ ω k.1` coincides
with `rggPointSet n ω`. -/
theorem rggSamplePointSet_comp_val {d : ℕ} (n : ℕ) (ω : ℕ → Fin d → ℝ) :
    rggSamplePointSet (fun k : Fin n ↦ ω k.1) = rggPointSet n ω := by
  ext x
  simp only [rggSamplePointSet_def, rggPointSet_def, Finset.mem_image, Finset.mem_univ,
    true_and, Finset.mem_range]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k.1, k.2, hk⟩, fun ⟨i, hi, hix⟩ ↦ ⟨⟨i, hi⟩, hix⟩⟩

/-- Canonical isomorphism between `rggSampleGraph r (fun k ↦ ω k.1)` and `rggSeqGraph n r ω`. -/
def rggSampleGraphIsoSeq {d : ℕ} (n : ℕ) (r : ℝ) (ω : ℕ → Fin d → ℝ) :
    rggSampleGraph r (fun k : Fin n ↦ ω k.1) ≃g rggSeqGraph n r ω where
  toFun x := ⟨x.1, (rggSamplePointSet_comp_val n ω) ▸ x.2⟩
  invFun x := ⟨x.1, (rggSamplePointSet_comp_val n ω).symm ▸ x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro a b
    rw [rggSampleGraph_adj, rggSeqGraph_adj]
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun hab ↦ h1 ?_, h2⟩
    · have hv : a.1 = b.1 := congrArg Subtype.val hab
      exact Subtype.ext hv
    · have hv := congrArg Subtype.val hab
      exact Subtype.ext hv

/-- Containment of a graph $H$ in `rggSampleGraph r Ψ` is characterized by an embedding-valued
index map `g : W → Fin n` separating distinct vertices and keeping edges within distance `r`. -/
theorem isContained_rggSampleGraph_iff {W : Type*} {H : SimpleGraph W} {d n : ℕ} {r : ℝ}
    {Ψ : Fin n → Fin d → ℝ} :
    H ⊑ rggSampleGraph r Ψ ↔
      ∃ g : W → Fin n,
        (∀ u v : W, u ≠ v → toEucl (Ψ (g u)) ≠ toEucl (Ψ (g v))) ∧
        (∀ u v : W, H.Adj u v → dist (toEucl (Ψ (g u))) (toEucl (Ψ (g v))) ≤ r) := by
  constructor
  · rintro ⟨f⟩
    have hmem : ∀ w : W, ∃ i : Fin n, toEucl (Ψ i) = (f w).1 := fun w ↦ by
      have hw := (f w).2
      simp only [Finset.mem_coe, rggSamplePointSet_def, Finset.mem_image, Finset.mem_univ,
        true_and] at hw
      exact hw
    choose g hg using hmem
    refine ⟨g, fun u v huv heq ↦ ?_, fun u v hadj ↦ ?_⟩
    · apply huv
      apply f.injective
      ext1
      exact (hg u).symm.trans (heq.trans (hg v))
    · have hadj' := (rggSampleGraph_adj r Ψ (f.toHom u) (f.toHom v)).mp (f.toHom.map_adj hadj)
      rw [hg u, hg v]
      exact hadj'.2
  · rintro ⟨g, hsep, hdist⟩
    refine ⟨⟨⟨fun w ↦ ⟨toEucl (Ψ (g w)), by
      simp only [Finset.mem_coe, rggSamplePointSet_def, Finset.mem_image, Finset.mem_univ,
        true_and]
      exact ⟨g w, rfl⟩⟩, fun {u v} hadj ↦ ?_⟩, fun u v heq ↦ ?_⟩⟩
    · rw [rggSampleGraph_adj]
      have hne : u ≠ v := H.ne_of_adj hadj
      exact ⟨fun hsub ↦ hsep u v hne (congrArg Subtype.val hsub), hdist u v hadj⟩
    · by_contra huv
      exact hsep u v huv (congrArg Subtype.val heq)

/-- For any finite graph $H$, the event `{Ψ | H ⊑ rggSampleGraph r Ψ}` is Borel measurable. -/
theorem measurableSet_isContained_rggSampleGraph {W : Type*} [Finite W] (H : SimpleGraph W)
    (d n : ℕ) (r : ℝ) :
    MeasurableSet {Ψ : Fin n → Fin d → ℝ | H ⊑ rggSampleGraph r Ψ} := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  have heq : {Ψ : Fin n → Fin d → ℝ | H ⊑ rggSampleGraph r Ψ} =
      ⋃ g : W → Fin n,
        (⋂ u : W, ⋂ v : W,
          if u ≠ v then {Ψ | toEucl (Ψ (g u)) ≠ toEucl (Ψ (g v))} else Set.univ) ∩
        (⋂ u : W, ⋂ v : W,
          if H.Adj u v then {Ψ | dist (toEucl (Ψ (g u))) (toEucl (Ψ (g v))) ≤ r}
          else Set.univ) := by
    ext Ψ
    simp only [Set.mem_ofPred_eq, isContained_rggSampleGraph_iff, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_iInter]
    refine exists_congr fun g ↦ and_congr ?_ ?_
    · refine forall₂_congr fun u v ↦ ?_
      split_ifs with h <;> simp [h]
    · refine forall₂_congr fun u v ↦ ?_
      split_ifs with h <;> simp [h]
  rw [heq]
  refine MeasurableSet.iUnion fun g ↦ MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun v ↦ ?_
    split_ifs
    · have hm : Measurable fun Ψ : Fin n → Fin d → ℝ ↦
          (toEucl (Ψ (g u)), toEucl (Ψ (g v))) :=
        ((measurable_toEucl d).comp (measurable_pi_apply (g u))).prodMk
          ((measurable_toEucl d).comp (measurable_pi_apply (g v)))
      exact isClosed_diagonal.isOpen_compl.measurableSet.preimage hm
    · exact MeasurableSet.univ
  · refine MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun v ↦ ?_
    split_ifs
    · have hm : Measurable fun Ψ : Fin n → Fin d → ℝ ↦
          dist (toEucl (Ψ (g u))) (toEucl (Ψ (g v))) :=
        ((measurable_toEucl d).comp (measurable_pi_apply (g u))).dist
          ((measurable_toEucl d).comp (measurable_pi_apply (g v)))
      exact measurableSet_le hm measurable_const
    · exact MeasurableSet.univ

/-- Distributional equivalence between the finite random geometric graph $\mathcal{G}(n, r, d)$
and the $n$-th graph $G_n$ in the coupled sequence $\widehat{\mathcal{G}}(r, d)$. -/
theorem measureReal_isContained_rggSample_eq_seq {W : Type*} [Finite W] (H : SimpleGraph W)
    (d n : ℕ) (r : ℝ) :
    (uniformSampleMeasure (Fin n) (uniformCubeMeasure d)).real
        {Ψ : Fin n → Fin d → ℝ | H ⊑ rggSampleGraph r Ψ} =
      (uniformCubeSeqMeasure d).real {ω : ℕ → Fin d → ℝ | H ⊑ rggSeqGraph n r ω} := by
  have hmp := measurePreserving_comp_uniformCubeSeqMeasure (ι := Fin n) d Fin.val_injective
  have hpre : (fun (ω : ℕ → Fin d → ℝ) (k : Fin n) ↦ ω k.1) ⁻¹'
      {Ψ : Fin n → Fin d → ℝ | H ⊑ rggSampleGraph r Ψ} =
      {ω : ℕ → Fin d → ℝ | H ⊑ rggSeqGraph n r ω} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    exact ⟨fun ⟨f⟩ ↦ ⟨(rggSampleGraphIsoSeq n r ω).toCopy.comp f⟩,
      fun ⟨f⟩ ↦ ⟨(rggSampleGraphIsoSeq n r ω).symm.toCopy.comp f⟩⟩
  rw [uniformSampleMeasure_def, ← hpre]
  exact (hmp.measureReal_preimage
    (measurableSet_isContained_rggSampleGraph H d n r).nullMeasurableSet).symm

end

end GeometricGraphModel

/-! ### 3. Threshold Radius, Little-o Condition, and Sharp Thresholds -/

section ThresholdDefinitions

/-- Critical threshold radius $r^*(h) = \sqrt{d} / (2h)$ for balanced trees of height $h$ in
dimension $d$. -/
noncomputable def rStar (d h : ℕ) : ℝ :=
  Real.sqrt (d : ℝ) / (2 * (h : ℝ))

/-- Definitional unfolding of `rStar`. -/
theorem rStar_def (d h : ℕ) : rStar d h = Real.sqrt (d : ℝ) / (2 * (h : ℝ)) := by rfl

@[simp]
theorem rStar_pos {d h : ℕ} (hd : 0 < d) (hh : 0 < h) : 0 < rStar d h := by
  rw [rStar_def]
  positivity

/-- Asymptotic condition $M(h) = o(h / \log h)$, stated as $M(h) \log h / h \to 0$. -/
def IsLittleOHDivLog (M : ℕ → ℕ) : Prop :=
  Tendsto (fun h : ℕ ↦ (M h : ℝ) * Real.log (h : ℝ) / (h : ℝ)) atTop (nhds 0)

/-- Definitional unfolding of `IsLittleOHDivLog`. -/
theorem isLittleOHDivLog_def (M : ℕ → ℕ) :
    IsLittleOHDivLog M =
      Tendsto (fun h : ℕ ↦ (M h : ℝ) * Real.log (h : ℝ) / (h : ℝ)) atTop (nhds 0) := by rfl

/-- Any constant sequence `h ↦ s` satisfies $s = o(h / \log h)$. -/
theorem isLittleOHDivLog_const (s : ℕ) : IsLittleOHDivLog (fun _ ↦ s) := by
  rw [isLittleOHDivLog_def]
  have hlog : Tendsto (fun h : ℕ ↦ Real.log (h : ℝ) / (h : ℝ)) atTop (nhds 0) := by
    have ht : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact ht.comp tendsto_natCast_atTop_atTop
  have hmul : Tendsto (fun h : ℕ ↦ (s : ℝ) * (Real.log (h : ℝ) / (h : ℝ))) atTop
      (nhds ((s : ℝ) * 0)) := tendsto_const_nhds.mul hlog
  simpa [mul_div_assoc, mul_zero] using hmul

/-- If $M(h) = o(h / \log h)$, then $M(h) / h \to 0$ as $h \to \infty$. -/
theorem tendsto_div_of_isLittleOHDivLog {M : ℕ → ℕ} (hM : IsLittleOHDivLog M) :
    Tendsto (fun h : ℕ ↦ (M h : ℝ) / (h : ℝ)) atTop (nhds 0) := by
  have hlog : ∀ᶠ h : ℕ in atTop, (0 : ℝ) ≤ (M h : ℝ) / (h : ℝ) ∧
      (M h : ℝ) / (h : ℝ) ≤ (M h : ℝ) * Real.log (h : ℝ) / (h : ℝ) := by
    filter_upwards [eventually_ge_atTop 3] with h hh
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le (by omega) hh
    have hlog1 : (1 : ℝ) ≤ Real.log (h : ℝ) := by
      rw [Real.le_log_iff_exp_le hh_pos]
      have hexp : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
      exact hexp.trans (by exact_mod_cast hh)
    refine ⟨by positivity, div_le_div_of_nonneg_right ?_ hh_pos.le⟩
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) hlog1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hM
    (hlog.mono fun _ h ↦ h.1) (hlog.mono fun _ h ↦ h.2)

/-- Sharp threshold property for the containment of a sequence of finite graphs $(T_h)_{h \ge 1}$
in $\mathcal{G}(|T_h|, r, d)$. -/
def IsBalancedTreeThreshold (d : ℕ) {V : ℕ → Type*} [∀ h, Fintype (V h)]
    (T : (h : ℕ) → SimpleGraph (V h)) (rStarFn : ℕ → ℝ) : Prop :=
  ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ r : ℕ → ℝ, (∀ h, 0 < r h) →
    ((∀ᶠ h in atTop, r h ≤ (1 - ε) * rStarFn h) →
      Tendsto (fun h ↦
        (uniformSampleMeasure (Fin (Fintype.card (V h))) (uniformCubeMeasure d)).real
          {Ψ | T h ⊑ rggSampleGraph (r h) Ψ}) atTop (nhds 0)) ∧
    ((∀ᶠ h in atTop, (1 + ε) * rStarFn h ≤ r h) →
      Tendsto (fun h ↦
        (uniformSampleMeasure (Fin (Fintype.card (V h))) (uniformCubeMeasure d)).real
          {Ψ | T h ⊑ rggSampleGraph (r h) Ψ}) atTop (nhds 1))

/-- Definitional unfolding of `IsBalancedTreeThreshold`. -/
theorem isBalancedTreeThreshold_def (d : ℕ) {V : ℕ → Type*} [∀ h, Fintype (V h)]
    (T : (h : ℕ) → SimpleGraph (V h)) (rStarFn : ℕ → ℝ) :
    IsBalancedTreeThreshold d T rStarFn =
      (∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ r : ℕ → ℝ, (∀ h, 0 < r h) →
        ((∀ᶠ h in atTop, r h ≤ (1 - ε) * rStarFn h) →
          Tendsto (fun h ↦
            (uniformSampleMeasure (Fin (Fintype.card (V h))) (uniformCubeMeasure d)).real
              {Ψ | T h ⊑ rggSampleGraph (r h) Ψ}) atTop (nhds 0)) ∧
        ((∀ᶠ h in atTop, (1 + ε) * rStarFn h ≤ r h) →
          Tendsto (fun h ↦
            (uniformSampleMeasure (Fin (Fintype.card (V h))) (uniformCubeMeasure d)).real
              {Ψ | T h ⊑ rggSampleGraph (r h) Ψ}) atTop (nhds 1))) := by rfl

/-- Asymptotic invariance of sharp thresholds: if `r₁` is a sharp threshold for `T` and
`r₁ h / r₂ h → 1` with `r₂ h > 0` eventually, then `r₂` is also a sharp threshold for `T`. -/
theorem isBalancedTreeThreshold_of_tendsto_div {d : ℕ} {V : ℕ → Type*} [∀ h, Fintype (V h)]
    {T : (h : ℕ) → SimpleGraph (V h)} {r₁ r₂ : ℕ → ℝ}
    (hr : IsBalancedTreeThreshold d T r₁) (hr2_pos : ∀ᶠ h in atTop, 0 < r₂ h)
    (hsim : Tendsto (fun h ↦ r₁ h / r₂ h) atTop (nhds 1)) :
    IsBalancedTreeThreshold d T r₂ := by
  intro ε hε r hr_pos
  have hε' : ε / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hε.1], by linarith [hε.2]⟩
  have h1 := hr (ε / 2) hε' r hr_pos
  have hratio : Tendsto (fun h ↦ r₂ h / r₁ h) atTop (nhds 1) := by
    simpa using hsim.inv₀ one_ne_zero
  constructor
  · intro hle
    apply h1.1
    have hupper : ∀ᶠ h in atTop, r₂ h / r₁ h ≤ (1 - ε / 2) / (1 - ε) := by
      have hgt : 1 < (1 - ε / 2) / (1 - ε) := by
        rw [one_lt_div (by linarith [hε.2])]; linarith [hε.1]
      exact hratio.eventually (eventually_le_nhds hgt)
    have hr1_pos : ∀ᶠ h in atTop, 0 < r₁ h := by
      have hpos1 : ∀ᶠ h in atTop, (0 : ℝ) < r₁ h / r₂ h :=
        hsim.eventually (eventually_gt_nhds zero_lt_one)
      filter_upwards [hr2_pos, hpos1] with h h2 h12
      exact (div_pos_iff_of_pos_right h2).mp h12
    filter_upwards [hle, hupper, hr1_pos] with h hle_h hup_h hr1_h
    have hmul : r₂ h ≤ (1 - ε / 2) / (1 - ε) * r₁ h := (div_le_iff₀ hr1_h).mp hup_h
    calc
      r h ≤ (1 - ε) * r₂ h := hle_h
      _ ≤ (1 - ε) * ((1 - ε / 2) / (1 - ε) * r₁ h) :=
        mul_le_mul_of_nonneg_left hmul (by linarith [hε.2])
      _ = (1 - ε / 2) * r₁ h := by
        have hne : 1 - ε ≠ 0 := by linarith [hε.2]
        field_simp [hne]
  · intro hge
    apply h1.2
    have hlower : ∀ᶠ h in atTop, (1 + ε / 2) / (1 + ε) ≤ r₂ h / r₁ h := by
      have hlt : (1 + ε / 2) / (1 + ε) < 1 := by
        rw [div_lt_one (by linarith [hε.1])]; linarith [hε.1]
      exact hratio.eventually (eventually_ge_nhds hlt)
    have hr1_pos : ∀ᶠ h in atTop, 0 < r₁ h := by
      have hpos1 : ∀ᶠ h in atTop, (0 : ℝ) < r₁ h / r₂ h :=
        hsim.eventually (eventually_gt_nhds zero_lt_one)
      filter_upwards [hr2_pos, hpos1] with h h2 h12
      exact (div_pos_iff_of_pos_right h2).mp h12
    filter_upwards [hge, hlower, hr1_pos] with h hge_h hlo_h hr1_h
    have hmul : (1 + ε / 2) / (1 + ε) * r₁ h ≤ r₂ h := (le_div_iff₀ hr1_h).mp hlo_h
    calc
      (1 + ε / 2) * r₁ h = (1 + ε) * ((1 + ε / 2) / (1 + ε) * r₁ h) := by
        have hne : 1 + ε ≠ 0 := by linarith [hε.1]
        field_simp [hne]
      _ ≤ (1 + ε) * r₂ h := mul_le_mul_of_nonneg_left hmul (by linarith [hε.1])
      _ ≤ r h := hge_h

end ThresholdDefinitions

end Papers.arxiv_2303_14229
