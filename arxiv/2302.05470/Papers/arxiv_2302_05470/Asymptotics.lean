module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agniv Sarkar, Eric Severson, "Properties of
   k-Descending Trees", arXiv:2302.05470 (v1), https://arxiv.org/abs/2302.05470v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05470.Defs
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Asymptotics of Row Lengths in $k$-Descending Trees

This module formalizes the depth function, row-length sequence, Odlyzko--Wilf Proposition 1,
existence and bounds for the asymptotic row-length constant $\rho(k)$, and Table 1 values for the
golden ratio $\varphi$-tree from Sections 2 and 3 of Sarkar and Severson (`arXiv:2302.05470v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_05470.iterParent` and `errata_row_lengths_max_unbounded`: iterated parent
  map $g_i$ and proof that $\{i \in \mathbb{N} : g_i = 0\}$ is unbounded above
  (`def:row-lengths`).
- `Papers.arxiv_2302_05470.depth` and `depth_eq_dist`: node depth as the first hitting time of
  $0$, coinciding with graph distance in `treeGraph k`.
- `Papers.arxiv_2302_05470.iterLeftmost`, `rowNodes`, `rowLength`: leftmost nodes
  $f_0 = 1$, $f_{i+1} = \lceil f_i \cdot k \rceil$, row node sets, and row lengths $r_d$.
- `Papers.arxiv_2302_05470.josephusConst` and `iterLeftmost_isEquivalent`: Odlyzko--Wilf
  constant $c(k) = \lim_{i \to \infty} f_i / k^i$ and $f_i \sim c(k) k^i$.
- `Papers.arxiv_2302_05470.rho`, `tendsto_rowLength_div_pow`, `rowLength_isEquivalent`, and
  `rho_bounds`: existence of $\rho(k) = \frac{k-1}{k} c(k)$ (`thm:rho_exists`) and bounds
  $\frac{k-1}{k} \le \rho(k) \le 1$ (`cor:rho_bounds`).
- `Papers.arxiv_2302_05470.iterLeftmost_goldenRatio_values`: Table 1 values (`fig:f_i-example`)
  for $k = \varphi$.
-/

public section

namespace Papers.arxiv_2302_05470

open Filter Topology Asymptotics

/-! ### Iterated Parent and Row-Length Erratum (`def:row-lengths`) -/

/-- The iterated parent sequence $g_0 = n$, $g_{i+1} = \lfloor g_i / k \rfloor$ from
`def:row-lengths`. -/
noncomputable def iterParent (k : ℝ) (i n : ℕ) : ℕ :=
  (parent k)^[i] n

theorem iterParent_def (k : ℝ) (i n : ℕ) : iterParent k i n = (parent k)^[i] n := by
  rw [iterParent]

@[simp]
theorem iterParent_zero (k : ℝ) (n : ℕ) : iterParent k 0 n = n := by
  simp [iterParent_def]

@[simp]
theorem iterParent_succ (k : ℝ) (i n : ℕ) :
    iterParent k (i + 1) n = parent k (iterParent k i n) := by
  rw [iterParent_def, Function.iterate_succ_apply', iterParent_def]

theorem iterParent_succ' (k : ℝ) (i n : ℕ) :
    iterParent k (i + 1) n = iterParent k i (parent k n) := by
  rw [iterParent_def, Function.iterate_succ_apply, iterParent_def]

theorem iterParent_add (k : ℝ) (i j n : ℕ) :
    iterParent k (i + j) n = iterParent k i (iterParent k j n) := by
  rw [iterParent_def, Function.iterate_add_apply, iterParent_def, iterParent_def]

/-- For every real $k > 1$ and $n \in \mathbb{N}$, the iterated parent sequence reaches $0$. -/
theorem exists_iterParent_eq_zero {k : ℝ} (hk : 1 < k) (n : ℕ) :
    ∃ i, iterParent k i n = 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, iterParent_zero k 0⟩
    · have hlt : parent k n < n := parent_lt_self hk hn
      obtain ⟨i, hi⟩ := ih (parent k n) hlt
      exact ⟨i + 1, by rw [iterParent_succ', hi]⟩

/-- Once the iterated parent sequence reaches $0$, it stays at $0$ for all subsequent indices. -/
theorem iterParent_eq_zero_of_le {k : ℝ} {n i j : ℕ}
    (hi : iterParent k i n = 0) (hij : i ≤ j) : iterParent k j n = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  rw [add_comm, iterParent_add, hi]
  induction m with
  | zero => exact iterParent_zero k 0
  | succ m ih => rw [iterParent_succ, ih, parent_zero]

/-- **Erratum (`def:row-lengths`)**: For any $k > 1$ and $n \in \mathbb{N}$, the set
$\{i \in \mathbb{N} : g_i = 0\}$ is unbounded above, so $\max(i : g_i = 0)$ does not exist;
the intended depth is $\min(i : g_i = 0)$. -/
theorem errata_row_lengths_max_unbounded {k : ℝ} (hk : 1 < k) (n : ℕ) :
    ¬ BddAbove {i : ℕ | iterParent k i n = 0} := by
  rintro ⟨M, hM⟩
  obtain ⟨i, hi⟩ := exists_iterParent_eq_zero hk n
  have hle : max i (M + 1) ≤ M :=
    hM (iterParent_eq_zero_of_le hi (le_max_left i (M + 1)))
  have hgt : M + 1 ≤ max i (M + 1) := le_max_right i (M + 1)
  omega

/-! ### Depth, Leftmost Nodes, Row Nodes, and Row Lengths (`def:row-lengths` repaired) -/

/-- The depth of node $n \in \mathbb{N}$ in the $k$-descending tree, defined as the least $i$
with $g_i = 0$ when $k > 1$ (and $0$ otherwise). -/
noncomputable def depth (k : ℝ) (n : ℕ) : ℕ := by
  classical exact if hk : 1 < k then Nat.find (exists_iterParent_eq_zero hk n) else 0

theorem depth_eq_iff {k : ℝ} (hk : 1 < k) (n d : ℕ) :
    depth k n = d ↔ iterParent k d n = 0 ∧ ∀ i < d, iterParent k i n ≠ 0 := by
  rw [depth]
  split_ifs
  classical
  exact Nat.find_eq_iff (exists_iterParent_eq_zero hk n)

@[simp]
theorem depth_zero (k : ℝ) : depth k 0 = 0 := by
  by_cases hk : 1 < k
  · exact (depth_eq_iff hk 0 0).mpr ⟨iterParent_zero k 0, fun i hi ↦ (Nat.not_lt_zero i hi).elim⟩
  · rw [depth]
    split_ifs
    rfl

theorem iterParent_depth {k : ℝ} (hk : 1 < k) (n : ℕ) :
    iterParent k (depth k n) n = 0 :=
  ((depth_eq_iff hk n (depth k n)).mp rfl).1

private lemma iterParent_lt_depth_ne_zero {k : ℝ} (hk : 1 < k) {n i : ℕ}
    (hi : i < depth k n) : iterParent k i n ≠ 0 :=
  ((depth_eq_iff hk n (depth k n)).mp rfl).2 i hi

theorem depth_eq_zero_iff {k : ℝ} (hk : 1 < k) (n : ℕ) : depth k n = 0 ↔ n = 0 := by
  rw [depth_eq_iff hk n 0]
  simp

theorem depth_pos {k : ℝ} (hk : 1 < k) {n : ℕ} (hn : 0 < n) : 0 < depth k n :=
  Nat.pos_of_ne_zero fun h0 ↦ hn.ne' ((depth_eq_zero_iff hk n).mp h0)

theorem depth_eq_succ_parent {k : ℝ} (hk : 1 < k) {n : ℕ} (hn : 0 < n) :
    depth k n = depth k (parent k n) + 1 := by
  rw [depth_eq_iff hk n (depth k (parent k n) + 1)]
  refine ⟨?_, fun i hi ↦ ?_⟩
  · rw [iterParent_succ', iterParent_depth hk]
  · cases i with
    | zero => simpa using hn.ne'
    | succ j =>
      rw [iterParent_succ']
      exact iterParent_lt_depth_ne_zero hk (Nat.succ_lt_succ_iff.mp hi)

theorem depth_mono {k : ℝ} (hk : 1 < k) : Monotone (depth k) := by
  intro m n hmn
  induction n using Nat.strongRecOn generalizing m with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [depth_zero]
      exact Nat.zero_le _
    · have hn : 0 < n := hm.trans_le hmn
      have hlt : parent k n < n := parent_lt_self hk hn
      have hpar : parent k m ≤ parent k n := parent_mono (zero_lt_one.trans hk) hmn
      rw [depth_eq_succ_parent hk hm, depth_eq_succ_parent hk hn]
      exact Nat.succ_le_succ (ih (parent k n) hlt hpar)

private lemma depth_le_succ_of_adj {k : ℝ} (hk : 1 < k) {a b : ℕ}
    (hadj : (treeGraph k).Adj a b) : depth k b ≤ depth k a + 1 := by
  rw [treeGraph_adj] at hadj
  rcases hadj with ⟨hne, hpar | hpar⟩
  · have ha : 0 < a := by
      refine Nat.pos_of_ne_zero fun ha0 ↦ hne ?_
      rw [← hpar, ha0, parent_zero]
    rw [depth_eq_succ_parent hk ha, hpar]
    omega
  · have hb : 0 < b := by
      refine Nat.pos_of_ne_zero fun hb0 ↦ hne ?_
      rw [← hpar, hb0, parent_zero]
    rw [depth_eq_succ_parent hk hb, hpar]

private lemma depth_le_add_walk_length {k : ℝ} (hk : 1 < k) {a b : ℕ}
    (w : (treeGraph k).Walk a b) : depth k b ≤ depth k a + w.length := by
  induction w with
  | nil => simp
  | cons hadj w ih =>
    have h1 := depth_le_succ_of_adj hk hadj
    rw [SimpleGraph.Walk.length_cons]
    omega

/-- For $k > 1$, the depth of node $n$ equals its graph distance from the root $0$ in
`treeGraph k`. -/
theorem depth_eq_dist {k : ℝ} (hk : 1 < k) (n : ℕ) : depth k n = (treeGraph k).dist 0 n := by
  apply le_antisymm
  · obtain ⟨w, hw⟩ := ((isTree_treeGraph hk).connected 0 n).exists_walk_length_eq_dist
    have hle := depth_le_add_walk_length hk w
    rw [depth_zero, zero_add, hw] at hle
    exact hle
  · induction n using Nat.strongRecOn with
    | ind n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [depth_zero]
      · have hlt : parent k n < n := parent_lt_self hk hn
        have hadj : (treeGraph k).Adj (parent k n) n := by
          rw [treeGraph_adj]
          exact ⟨hlt.ne, Or.inr rfl⟩
        have htri := (isTree_treeGraph hk).connected.dist_triangle
          (u := 0) (v := parent k n) (w := n)
        have hdist1 : (treeGraph k).dist (parent k n) n ≤ 1 :=
          SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj .nil)
        have hih := ih (parent k n) hlt
        rw [depth_eq_succ_parent hk hn]
        omega

/-- The leftmost-node sequence $f_0 = 1$, $f_{i+1} = \lceil f_i \cdot k \rceil$. -/
noncomputable def iterLeftmost (k : ℝ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => ⌈(iterLeftmost k i : ℝ) * k⌉₊

@[simp]
theorem iterLeftmost_zero (k : ℝ) : iterLeftmost k 0 = 1 := by
  rw [iterLeftmost]

@[simp]
theorem iterLeftmost_succ (k : ℝ) (i : ℕ) :
    iterLeftmost k (i + 1) = ⌈(iterLeftmost k i : ℝ) * k⌉₊ := by
  rw [iterLeftmost]

theorem iterLeftmost_pos {k : ℝ} (hk : 1 < k) (i : ℕ) : 0 < iterLeftmost k i := by
  have hk₀ : 0 < k := zero_lt_one.trans hk
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iterLeftmost_succ, Nat.ceil_pos]
    positivity

theorem iterLeftmost_strictMono {k : ℝ} (hk : 1 < k) : StrictMono (iterLeftmost k) := by
  refine strictMono_nat_of_lt_succ fun i ↦ ?_
  rw [iterLeftmost_succ, Nat.lt_ceil]
  have hi : (0 : ℝ) < (iterLeftmost k i : ℝ) := Nat.cast_pos.mpr (iterLeftmost_pos hk i)
  exact lt_mul_of_one_lt_right hi hk

private lemma le_parent_iff_ceil_le {k : ℝ} (hk : 0 < k) (m n : ℕ) :
    m ≤ parent k n ↔ ⌈(m : ℝ) * k⌉₊ ≤ n := by
  have hnonneg : 0 ≤ (n : ℝ) / k := div_nonneg (Nat.cast_nonneg n) hk.le
  rw [parent_def, Nat.le_floor_iff hnonneg, le_div_iff₀ hk, Nat.ceil_le]

private lemma depth_le_iff_lt_iterLeftmost {k : ℝ} (hk : 1 < k) (d n : ℕ) :
    depth k n ≤ d ↔ n < iterLeftmost k d := by
  have hk₀ : 0 < k := zero_lt_one.trans hk
  induction d generalizing n with
  | zero =>
    rw [iterLeftmost_zero, Nat.lt_one_iff, Nat.le_zero, depth_eq_zero_iff hk]
  | succ d ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [depth_zero, Nat.zero_le, true_iff]
      exact iterLeftmost_pos hk (d + 1)
    · have h1 : depth k n ≤ d + 1 ↔ depth k (parent k n) ≤ d := by
        rw [depth_eq_succ_parent hk hn, Nat.add_le_add_iff_right]
      have h2 : parent k n < iterLeftmost k d ↔ n < iterLeftmost k (d + 1) := by
        rw [← not_le, ← not_le, not_iff_not, le_parent_iff_ceil_le hk₀, iterLeftmost_succ]
      exact h1.trans ((ih (parent k n)).trans h2)

/-- The finite set of nodes at depth $d$ in the $k$-descending tree. -/
noncomputable def rowNodes (k : ℝ) (d : ℕ) : Finset ℕ :=
  if d = 0 then {0} else Finset.Ico (iterLeftmost k (d - 1)) (iterLeftmost k d)

theorem rowNodes_def (k : ℝ) (d : ℕ) :
    rowNodes k d =
      if d = 0 then {0} else Finset.Ico (iterLeftmost k (d - 1)) (iterLeftmost k d) := by
  rw [rowNodes]

@[simp]
theorem rowNodes_zero (k : ℝ) : rowNodes k 0 = {0} := by
  rw [rowNodes_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

theorem rowNodes_one (k : ℝ) : rowNodes k 1 = Finset.Ico 1 ⌈k⌉₊ := by
  rw [rowNodes_def, ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero]
  simp

theorem mem_rowNodes_iff {k : ℝ} (hk : 1 < k) (d n : ℕ) :
    n ∈ rowNodes k d ↔ depth k n = d := by
  cases d with
  | zero =>
    rw [rowNodes_zero, Finset.mem_singleton, depth_eq_zero_iff hk]
  | succ d =>
    rw [rowNodes_def, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero d),
      Nat.add_sub_cancel, Finset.mem_Ico, ← not_lt, ← depth_le_iff_lt_iterLeftmost hk d n,
      ← depth_le_iff_lt_iterLeftmost hk (d + 1) n]
    omega

theorem setOf_depth_eq {k : ℝ} (hk : 1 < k) (d : ℕ) :
    {n : ℕ | depth k n = d} = (rowNodes k d : Set ℕ) := by
  ext n
  simp [mem_rowNodes_iff hk]

theorem rowNodes_succ_eq_biUnion {k : ℝ} (hk : 1 < k) {d : ℕ} (hd : 0 < d) :
    rowNodes k (d + 1) = (rowNodes k d).biUnion (children k) := by
  ext c
  rw [mem_rowNodes_iff hk, Finset.mem_biUnion]
  constructor
  · intro hc
    have hc_pos : 0 < c := by
      refine Nat.pos_of_ne_zero fun hc0 ↦ ?_
      rw [hc0, depth_zero] at hc
      omega
    rw [depth_eq_succ_parent hk hc_pos, Nat.succ_inj] at hc
    exact ⟨parent k c, (mem_rowNodes_iff hk d _).mpr hc, (mem_children_iff hk c _).mpr rfl⟩
  · rintro ⟨u, hu, hcu⟩
    rw [mem_rowNodes_iff hk] at hu
    rw [mem_children_iff hk] at hcu
    have hpar_pos : 0 < parent k c := by
      rw [hcu]
      exact Nat.pos_of_ne_zero fun hu0 ↦ by
        rw [hu0, depth_zero] at hu
        omega
    have hc_pos : 0 < c := by
      refine Nat.pos_of_ne_zero fun hc0 ↦ ?_
      rw [hc0, parent_zero] at hpar_pos
      omega
    rw [depth_eq_succ_parent hk hc_pos, hcu, hu]

/-- The row-length sequence $r_d = |\{n \in \mathbb{N} : \mathrm{depth}(n) = d\}|$
(`def:row-lengths`). -/
noncomputable def rowLength (k : ℝ) (d : ℕ) : ℕ :=
  (rowNodes k d).card

theorem rowLength_def (k : ℝ) (d : ℕ) : rowLength k d = (rowNodes k d).card := by
  rw [rowLength]

theorem rowLength_eq_ncard {k : ℝ} (hk : 1 < k) (d : ℕ) :
    rowLength k d = Set.ncard {n : ℕ | depth k n = d} := by
  rw [setOf_depth_eq hk d, Set.ncard_coe_finset, rowLength_def]

@[simp]
theorem rowLength_zero (k : ℝ) : rowLength k 0 = 1 := by
  rw [rowLength_def, rowNodes_zero, Finset.card_singleton]

theorem rowLength_eq_sub {k : ℝ} (hk : 1 < k) {d : ℕ} (hd : 0 < d) :
    rowLength k d = iterLeftmost k d - iterLeftmost k (d - 1) := by
  have hle : iterLeftmost k (d - 1) ≤ iterLeftmost k d :=
    (iterLeftmost_strictMono hk).monotone (Nat.sub_le d 1)
  have hunion : Finset.Ico 0 (iterLeftmost k (d - 1)) ∪ rowNodes k d =
      Finset.Ico 0 (iterLeftmost k d) := by
    rw [rowNodes_def, ite_eq_right_iff.mpr fun h ↦ absurd h hd.ne']
    exact Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) hle
  have hdisj : Disjoint (Finset.Ico 0 (iterLeftmost k (d - 1))) (rowNodes k d) := by
    rw [Finset.disjoint_left, rowNodes_def, ite_eq_right_iff.mpr fun h ↦ absurd h hd.ne']
    intro x hx1 hx2
    rw [Finset.mem_Ico] at hx1 hx2
    omega
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, Nat.card_Ico, Nat.card_Ico, tsub_zero, tsub_zero,
    ← rowLength_def] at hcard
  exact Nat.eq_sub_of_add_eq' hcard

theorem rowLength_one {k : ℝ} (hk : 1 < k) : rowLength k 1 = ⌈k⌉₊ - 1 := by
  rw [rowLength_eq_sub hk one_pos, Nat.sub_self, iterLeftmost_zero,
    show iterLeftmost k 1 = ⌈k⌉₊ by
      rw [iterLeftmost_succ, iterLeftmost_zero, Nat.cast_one, one_mul]]

theorem rowLength_succ_eq_sum_childCount {k : ℝ} (hk : 1 < k) {d : ℕ} (hd : 0 < d) :
    rowLength k (d + 1) = ∑ u ∈ rowNodes k d, childCount k u := by
  rw [rowLength_def, rowNodes_succ_eq_biUnion hk hd,
    Finset.card_biUnion fun u _ v _ huv ↦ children_disjoint hk huv]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [childCount_def]

/-! ### Odlyzko--Wilf Proposition 1, $\rho(k)$ Existence (`thm:rho_exists`), and Bounds
(`cor:rho_bounds`) -/

/-- The Odlyzko--Wilf constant $c(k) = \sup_{i \in \mathbb{N}} f_i / k^i =
\lim_{i \to \infty} f_i / k^i$. -/
noncomputable def josephusConst (k : ℝ) : ℝ :=
  ⨆ i : ℕ, (iterLeftmost k i : ℝ) / k ^ i

theorem josephusConst_def (k : ℝ) :
    josephusConst k = ⨆ i : ℕ, (iterLeftmost k i : ℝ) / k ^ i := by
  rw [josephusConst]

theorem monotone_iterLeftmost_div_pow {k : ℝ} (hk : 1 < k) :
    Monotone (fun i : ℕ ↦ (iterLeftmost k i : ℝ) / k ^ i) := by
  have hk₀ : 0 < k := zero_lt_one.trans hk
  refine monotone_nat_of_le_succ fun i ↦ ?_
  have hceil : (iterLeftmost k i : ℝ) * k ≤ (iterLeftmost k (i + 1) : ℝ) := by
    rw [iterLeftmost_succ]
    exact Nat.le_ceil _
  have hpow : 0 < k ^ (i + 1) := pow_pos hk₀ (i + 1)
  calc (iterLeftmost k i : ℝ) / k ^ i
      = ((iterLeftmost k i : ℝ) * k) / k ^ (i + 1) := by
        rw [pow_succ, mul_div_mul_right _ _ hk₀.ne']
    _ ≤ (iterLeftmost k (i + 1) : ℝ) / k ^ (i + 1) :=
        div_le_div_of_nonneg_right hceil hpow.le

private lemma iterLeftmost_div_pow_le_geom {k : ℝ} (hk : 1 < k) (n : ℕ) :
    (iterLeftmost k n : ℝ) / k ^ n ≤ ∑ i ∈ Finset.range (n + 1), (k⁻¹) ^ i := by
  have hk₀ : 0 < k := zero_lt_one.trans hk
  induction n with
  | zero => simp
  | succ n ih =>
    have hk_pow : 0 < k ^ (n + 1) := pow_pos hk₀ (n + 1)
    have hmul_nonneg : 0 ≤ (iterLeftmost k n : ℝ) * k := by positivity
    have hceil : (iterLeftmost k (n + 1) : ℝ) < (iterLeftmost k n : ℝ) * k + 1 := by
      rw [iterLeftmost_succ]
      exact Nat.ceil_lt_add_one hmul_nonneg
    have hstep : (iterLeftmost k (n + 1) : ℝ) / k ^ (n + 1) <
        (iterLeftmost k n : ℝ) / k ^ n + (k⁻¹) ^ (n + 1) := by
      calc (iterLeftmost k (n + 1) : ℝ) / k ^ (n + 1)
          < ((iterLeftmost k n : ℝ) * k + 1) / k ^ (n + 1) :=
            div_lt_div_of_pos_right hceil hk_pow
        _ = (iterLeftmost k n : ℝ) / k ^ n + (k⁻¹) ^ (n + 1) := by
            rw [add_div, inv_pow, one_div]
            congr 1
            rw [pow_succ, mul_div_mul_right _ _ hk₀.ne']
    rw [Finset.sum_range_succ]
    linarith

theorem iterLeftmost_div_pow_lt {k : ℝ} (hk : 1 < k) (n : ℕ) :
    (iterLeftmost k n : ℝ) / k ^ n < k / (k - 1) := by
  have hk₀ : 0 < k := zero_lt_one.trans hk
  have hk_sub : 0 < k - 1 := sub_pos.mpr hk
  have hinv_pos : 0 < k⁻¹ := inv_pos.mpr hk₀
  have hinv_lt : k⁻¹ < 1 := inv_lt_one_of_one_lt₀ hk
  have hsum_eq : ∑ i ∈ Finset.range (n + 1), (k⁻¹) ^ i =
      (1 - (k⁻¹) ^ (n + 1)) / (1 - k⁻¹) := by
    rw [geom_sum_eq hinv_lt.ne, ← neg_sub (1 : ℝ) ((k⁻¹) ^ (n + 1)),
      ← neg_sub (1 : ℝ) k⁻¹, neg_div_neg_eq]
  have hsum_lt : ∑ i ∈ Finset.range (n + 1), (k⁻¹) ^ i < k / (k - 1) := by
    rw [hsum_eq]
    have hpow_pos : 0 < (k⁻¹) ^ (n + 1) := pow_pos hinv_pos (n + 1)
    have hden_pos : 0 < 1 - k⁻¹ := sub_pos.mpr hinv_lt
    calc (1 - (k⁻¹) ^ (n + 1)) / (1 - k⁻¹)
        < 1 / (1 - k⁻¹) := div_lt_div_of_pos_right (by linarith) hden_pos
      _ = k / (k - 1) := by field_simp [hk₀.ne', hk_sub.ne']
  exact (iterLeftmost_div_pow_le_geom hk n).trans_lt hsum_lt

private lemma bddAbove_iterLeftmost_div_pow {k : ℝ} (hk : 1 < k) :
    BddAbove (Set.range (fun i : ℕ ↦ (iterLeftmost k i : ℝ) / k ^ i)) :=
  ⟨k / (k - 1), Set.forall_mem_range.mpr fun n ↦ (iterLeftmost_div_pow_lt hk n).le⟩

theorem tendsto_iterLeftmost_div_pow {k : ℝ} (hk : 1 < k) :
    Tendsto (fun i : ℕ ↦ (iterLeftmost k i : ℝ) / k ^ i) atTop (𝓝 (josephusConst k)) := by
  rw [josephusConst_def]
  exact tendsto_atTop_ciSup (monotone_iterLeftmost_div_pow hk)
    (bddAbove_iterLeftmost_div_pow hk)

theorem one_le_josephusConst {k : ℝ} (hk : 1 < k) : 1 ≤ josephusConst k := by
  rw [josephusConst_def]
  have h0 : (1 : ℝ) = (iterLeftmost k 0 : ℝ) / k ^ 0 := by simp
  rw [h0]
  exact le_ciSup (bddAbove_iterLeftmost_div_pow hk) 0

theorem josephusConst_le {k : ℝ} (hk : 1 < k) : josephusConst k ≤ k / (k - 1) := by
  rw [josephusConst_def]
  exact ciSup_le fun n ↦ (iterLeftmost_div_pow_lt hk n).le

theorem iterLeftmost_isEquivalent {k : ℝ} (hk : 1 < k) :
    (fun i : ℕ ↦ (iterLeftmost k i : ℝ)) ~[atTop] (fun i ↦ josephusConst k * k ^ i) := by
  refine isEquivalent_of_tendsto_one ?_
  have hc_pos : 0 < josephusConst k := zero_lt_one.trans_le (one_le_josephusConst hk)
  have hdiv : Tendsto (fun i : ℕ ↦ ((iterLeftmost k i : ℝ) / k ^ i) / josephusConst k)
      atTop (𝓝 (josephusConst k / josephusConst k)) :=
    (tendsto_iterLeftmost_div_pow hk).div_const (josephusConst k)
  rw [div_self hc_pos.ne'] at hdiv
  refine hdiv.congr fun i ↦ ?_
  rw [Pi.div_apply, div_div, mul_comm (k ^ i) (josephusConst k)]

/-- The asymptotic row-length constant $\rho(k) = \lim_{d \to \infty} r_d / k^d$ (`def:rho`). -/
noncomputable def rho (k : ℝ) : ℝ :=
  Filter.limUnder atTop (fun d : ℕ ↦ (rowLength k d : ℝ) / k ^ d)

theorem rho_def (k : ℝ) :
    rho k = Filter.limUnder atTop (fun d : ℕ ↦ (rowLength k d : ℝ) / k ^ d) := by
  rw [rho]

theorem tendsto_rowLength_div_pow_eq {k : ℝ} (hk : 1 < k) :
    Tendsto (fun d : ℕ ↦ (rowLength k d : ℝ) / k ^ d) atTop
      (𝓝 (((k - 1) / k) * josephusConst k)) := by
  have hk₀ : 0 < k := zero_lt_one.trans hk
  rw [← tendsto_add_atTop_iff_nat 1]
  have h_eq : (fun d : ℕ ↦ (rowLength k (d + 1) : ℝ) / k ^ (d + 1)) =
      (fun d : ℕ ↦ (iterLeftmost k (d + 1) : ℝ) / k ^ (d + 1) -
        k⁻¹ * ((iterLeftmost k d : ℝ) / k ^ d)) := by
    ext d
    have hsub : iterLeftmost k d ≤ iterLeftmost k (d + 1) :=
      (iterLeftmost_strictMono hk).monotone (Nat.le_succ d)
    have hr : (rowLength k (d + 1) : ℝ) =
        (iterLeftmost k (d + 1) : ℝ) - (iterLeftmost k d : ℝ) := by
      rw [rowLength_eq_sub hk (by omega : 0 < d + 1), Nat.add_sub_cancel, Nat.cast_sub hsub]
    rw [hr, sub_div]
    congr 1
    rw [pow_succ]
    field_simp [hk₀.ne']
  rw [h_eq]
  have h1 : Tendsto (fun d : ℕ ↦ (iterLeftmost k (d + 1) : ℝ) / k ^ (d + 1))
      atTop (𝓝 (josephusConst k)) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_iterLeftmost_div_pow hk)
  have h2 : Tendsto (fun d : ℕ ↦ k⁻¹ * ((iterLeftmost k d : ℝ) / k ^ d))
      atTop (𝓝 (k⁻¹ * josephusConst k)) :=
    tendsto_const_nhds.mul (tendsto_iterLeftmost_div_pow hk)
  have hlim : josephusConst k - k⁻¹ * josephusConst k =
      ((k - 1) / k) * josephusConst k := by
    field_simp [hk₀.ne']
  rw [← hlim]
  exact h1.sub h2

theorem rho_eq_mul_josephusConst {k : ℝ} (hk : 1 < k) :
    rho k = ((k - 1) / k) * josephusConst k := by
  rw [rho_def]
  exact (tendsto_rowLength_div_pow_eq hk).limUnder_eq

/-- **Theorem (`thm:rho_exists`)**: For every $k > 1$,
$\lim_{d \to \infty} r_d / k^d = \rho(k)$. -/
theorem tendsto_rowLength_div_pow {k : ℝ} (hk : 1 < k) :
    Tendsto (fun d : ℕ ↦ (rowLength k d : ℝ) / k ^ d) atTop (𝓝 (rho k)) := by
  rw [rho_eq_mul_josephusConst hk]
  exact tendsto_rowLength_div_pow_eq hk

/-- **Theorem (`thm:rho_exists`)**: For every $k > 1$, $r_d \sim \rho(k) \cdot k^d$ as
$d \to \infty$. -/
theorem rowLength_isEquivalent {k : ℝ} (hk : 1 < k) :
    (fun d : ℕ ↦ (rowLength k d : ℝ)) ~[atTop] (fun d ↦ rho k * k ^ d) := by
  refine isEquivalent_of_tendsto_one ?_
  have hk₀ : 0 < k := zero_lt_one.trans hk
  have hrho_pos : 0 < rho k := by
    rw [rho_eq_mul_josephusConst hk]
    exact mul_pos (div_pos (sub_pos.mpr hk) hk₀)
      (zero_lt_one.trans_le (one_le_josephusConst hk))
  have hdiv : Tendsto (fun d : ℕ ↦ ((rowLength k d : ℝ) / k ^ d) / rho k)
      atTop (𝓝 (rho k / rho k)) :=
    (tendsto_rowLength_div_pow hk).div_const (rho k)
  rw [div_self hrho_pos.ne'] at hdiv
  refine hdiv.congr fun d ↦ ?_
  rw [Pi.div_apply, div_div, mul_comm (k ^ d) (rho k)]

/-- **Corollary (`cor:rho_bounds`)**: For every $k > 1$,
$\frac{k-1}{k} \le \rho(k) \le 1$. -/
theorem rho_bounds {k : ℝ} (hk : 1 < k) : (k - 1) / k ≤ rho k ∧ rho k ≤ 1 := by
  have hk₀ : 0 < k := zero_lt_one.trans hk
  have hk_sub : 0 < k - 1 := sub_pos.mpr hk
  have hfactor : 0 ≤ (k - 1) / k := (div_pos hk_sub hk₀).le
  rw [rho_eq_mul_josephusConst hk]
  constructor
  · calc (k - 1) / k = ((k - 1) / k) * 1 := (mul_one _).symm
      _ ≤ ((k - 1) / k) * josephusConst k :=
          mul_le_mul_of_nonneg_left (one_le_josephusConst hk) hfactor
  · calc ((k - 1) / k) * josephusConst k ≤ ((k - 1) / k) * (k / (k - 1)) :=
          mul_le_mul_of_nonneg_left (josephusConst_le hk) hfactor
      _ = 1 := by field_simp [hk₀.ne', hk_sub.ne']

/-! ### Golden Ratio Tree Table 1 Consistency Check (`fig:f_i-example`) -/

/-- Explicit values $f_0 = 1, f_1 = 2, f_2 = 4, f_3 = 7, f_4 = 12, f_5 = 20$ for $k = \varphi$
from Table 1 (`fig:f_i-example`). -/
theorem iterLeftmost_goldenRatio_values :
    iterLeftmost Real.goldenRatio 0 = 1 ∧
      iterLeftmost Real.goldenRatio 1 = 2 ∧
      iterLeftmost Real.goldenRatio 2 = 4 ∧
      iterLeftmost Real.goldenRatio 3 = 7 ∧
      iterLeftmost Real.goldenRatio 4 = 12 ∧
      iterLeftmost Real.goldenRatio 5 = 20 := by
  have hsqrt_lo : (2.2 : ℝ) < √5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsqrt_hi : √5 < (2.3 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hphi_lo : (1.6 : ℝ) < Real.goldenRatio := by
    rw [Real.goldenRatio]
    linarith
  have hphi_hi : Real.goldenRatio < (1.65 : ℝ) := by
    rw [Real.goldenRatio]
    linarith
  have h0 : iterLeftmost Real.goldenRatio 0 = 1 := iterLeftmost_zero _
  have h1 : iterLeftmost Real.goldenRatio 1 = 2 := by
    rw [iterLeftmost_succ, h0, Nat.cast_one, one_mul, Nat.ceil_eq_iff (by norm_num)]
    norm_num
    constructor <;> linarith
  have h2 : iterLeftmost Real.goldenRatio 2 = 4 := by
    rw [iterLeftmost_succ, h1, Nat.ceil_eq_iff (by norm_num)]
    norm_num
    constructor <;> linarith
  have h3 : iterLeftmost Real.goldenRatio 3 = 7 := by
    rw [iterLeftmost_succ, h2, Nat.ceil_eq_iff (by norm_num)]
    norm_num
    constructor <;> linarith
  have h4 : iterLeftmost Real.goldenRatio 4 = 12 := by
    rw [iterLeftmost_succ, h3, Nat.ceil_eq_iff (by norm_num)]
    norm_num
    constructor <;> linarith
  have h5 : iterLeftmost Real.goldenRatio 5 = 20 := by
    rw [iterLeftmost_succ, h4, Nat.ceil_eq_iff (by norm_num)]
    norm_num
    constructor <;> linarith
  exact ⟨h0, h1, h2, h3, h4, h5⟩

end Papers.arxiv_2302_05470
