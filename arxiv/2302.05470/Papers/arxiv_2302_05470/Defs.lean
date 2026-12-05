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

public import PaperLib.Combinatorics.FailedZeroForcing.KaryTree
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Combinatorics.Quiver.Arborescence
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Order.Interval.Finset.Nat

/-!
# $k$-Descending Trees: Core Definitions and Child-Count Structure

This module formalizes the foundational definitions and child-count results for $k$-descending
trees from Sections 1, 2, and 4 of Sarkar and Severson (`arXiv:2302.05470v1`), using Mathlib's
`SimpleGraph.IsTree`, `Quiver.Arborescence`, `Finset.Ico`, and floor/ceiling/fractional-part APIs,
together with canonical rooted $k$-ary tree predicates (`SimpleGraph.IsRootedKaryTree` and
`SimpleGraph.IsTree.children`).

## Main declarations

- `Papers.arxiv_2302_05470.parent`: the parent map $n \mapsto \lfloor n / k \rfloor$ on
  $\mathbb{N}$.
- `Papers.arxiv_2302_05470.treeGraph` and `isTree_treeGraph`: the $k$-descending tree as an
  acyclic connected `SimpleGraph ℕ` (`SimpleGraph.IsTree`).
- `Papers.arxiv_2302_05470.TreeVertex`, `instQuiverTreeVertex`, and `arborescence_treeVertex`:
  the directed $k$-descending tree rooted at $0$ as a `Quiver.Arborescence`.
- `Papers.arxiv_2302_05470.children` and `childCount`: the finite set of children of $n$ and its
  cardinality $h(n)$.
- `Papers.arxiv_2302_05470.smallest_child`: $\min(\mathrm{children}(n)) = \lceil n k \rceil$.
- `Papers.arxiv_2302_05470.average_childCount_tendsto`: Cesàro average
  $\lim_{N \to \infty} \frac{1}{N} \sum_{n=0}^{N-1} h(n) = k$.
- `Papers.arxiv_2302_05470.countIndicator`, `floorRange`, `ceilRange`, and
  `childCount_eq_floor_or_ceil`: classification of $h(n) \in \{\lfloor k \rfloor, \lceil k \rceil\}$
  via $\{n k\}$.
- `Papers.arxiv_2302_05470.IsCompleteKAryTree`, `isKAryTree_treeGraph`, and
  `isCompleteKAryTree_sector_one`: complete $k$-ary trees over `SimpleGraph.IsTree.children`, the
  rooted $k$-ary structure of integer $k$-descending trees (`SimpleGraph.IsRootedKaryTree`), and
  complete $k$-ary instantiation on the sector rooted at $1$.
- `Papers.arxiv_2302_05470.Rhythm`, `rhythmicChildren`, and `isRhythmicTree_of_rat`: rhythmic
  trees and coincidence with rational $k$-descending trees.
- `Papers.arxiv_2302_05470.ascParent`: the $k$-ascending parent map
  $n \mapsto \lceil n / k \rceil$.

## Source correspondence

- `def:k-ary-tree`: `SimpleGraph.IsRootedKaryTree`, `IsCompleteKAryTree`,
  `IsCompleteKAryTree.isRootedKaryTree`, `isKAryTree_treeGraph`, `isCompleteKAryTree_sector_one`.
- `def:rhythm` and `def:rhythm-tree`: `Rhythm`, `rhythmicChildren`, `isRhythmicTree_of_rat`.
- `def:k-tree`: `parent`, `treeGraph`, `isTree_treeGraph`, `TreeVertex`, `instQuiverTreeVertex`,
  `arborescence_treeVertex`.
- `def:child-count`: `children`, `childCount`.
- `rem:smallest-child`: `smallest_child`.
- `rem:average-children`: `average_childCount_tendsto`.
- `def:child-count-ind`: `countIndicator`, `floorRange`, `ceilRange`.
- `lem:child-count`: `childCount_eq_floor_or_ceil`.
- `def:cci-graph` (ranges): `cciCeilRange`.
- `def:k-asc-tree`: `ascParent`, `ascParent_one`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for errata in subsequent sections).
-/

@[expose] public section

namespace Papers.arxiv_2302_05470

open Filter Topology

/-! ### Parent Map and Tree Structure (`def:k-tree`) -/

/-- The parent of a node $n \in \mathbb{N}$ in the $k$-descending tree, defined by
$\mathrm{parent}_k(n) = \lfloor n / k \rfloor$. -/
noncomputable def parent (k : ℝ) (n : ℕ) : ℕ :=
  ⌊(n : ℝ) / k⌋₊

theorem parent_def (k : ℝ) (n : ℕ) : parent k n = ⌊(n : ℝ) / k⌋₊ :=
  rfl

@[simp]
theorem parent_zero (k : ℝ) : parent k 0 = 0 := by
  simp [parent]

theorem parent_eq_iff {k : ℝ} (hk : 0 < k) (c n : ℕ) :
    parent k c = n ↔ (n : ℝ) * k ≤ (c : ℝ) ∧ (c : ℝ) < ((n + 1 : ℕ) : ℝ) * k := by
  have hc : 0 ≤ (c : ℝ) / k := div_nonneg (Nat.cast_nonneg c) hk.le
  rw [parent_def, Nat.floor_eq_iff hc, le_div_iff₀ hk, div_lt_iff₀ hk, Nat.cast_add_one]

theorem parent_lt_self {k : ℝ} (hk : 1 < k) {n : ℕ} (hn : 0 < n) : parent k n < n := by
  have hk₀ : 0 < k := zero_lt_one.trans hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [parent_def, Nat.floor_lt (div_nonneg hn_pos.le hk₀.le), div_lt_iff₀ hk₀]
  exact lt_mul_of_one_lt_right hn_pos hk

theorem parent_mono {k : ℝ} (hk : 0 < k) : Monotone (parent k) := by
  intro m n hmn
  exact Nat.floor_mono (div_le_div_of_nonneg_right (Nat.cast_le.mpr hmn) hk.le)

/-- The undirected simple graph on $\mathbb{N}$ whose edges join each positive integer $n$ to its
parent $\lfloor n / k \rfloor$. -/
def treeGraph (k : ℝ) : SimpleGraph ℕ where
  Adj u v := u ≠ v ∧ (parent k u = v ∨ parent k v = u)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem treeGraph_adj (k : ℝ) (u v : ℕ) :
    (treeGraph k).Adj u v ↔ u ≠ v ∧ (parent k u = v ∨ parent k v = u) :=
  Iff.rfl

private lemma treeGraph_reachable_zero {k : ℝ} (hk : 1 < k) (n : ℕ) :
    (treeGraph k).Reachable n 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact SimpleGraph.Reachable.refl 0
    · have hlt : parent k n < n := parent_lt_self hk hn
      have hadj : (treeGraph k).Adj n (parent k n) := ⟨hlt.ne', Or.inl rfl⟩
      exact hadj.reachable.trans (ih (parent k n) hlt)

private lemma treeGraph_eq_parent_of_adj_lt {k : ℝ} (hk : 1 < k) {u v : ℕ}
    (hadj : (treeGraph k).Adj u v) (hvu : v < u) : parent k u = v := by
  rcases hadj.2 with h | h
  · exact h
  · exfalso
    rcases Nat.eq_zero_or_pos v with rfl | hv
    · simp only [parent_zero] at h
      omega
    · have := parent_lt_self hk hv
      omega

private lemma trail_up_strictMono {k : ℝ} (hk : 1 < k) {u w v : ℕ}
    (hadj : (treeGraph k).Adj u w) (q : (treeGraph k).Walk w v)
    (htrail : (SimpleGraph.Walk.cons hadj q).IsTrail) (huw : u < w) : u < v := by
  induction q generalizing u with
  | nil => exact huw
  | @cons w x v hadj2 r ih =>
    have h_ne : u ≠ x := by
      intro hux
      subst hux
      rw [SimpleGraph.Walk.isTrail_cons] at htrail
      have hmem : s(u, w) ∈ (SimpleGraph.Walk.cons hadj2 r).edges := by
        simp [Sym2.eq_swap]
      exact htrail.2 hmem
    have hpw : parent k w = u := treeGraph_eq_parent_of_adj_lt hk hadj.symm huw
    have hwx : w < x := by
      rcases lt_trichotomy x w with hlt | rfl | hgt
      · exact absurd (hpw.symm.trans (treeGraph_eq_parent_of_adj_lt hk hadj2 hlt)) h_ne
      · exact absurd rfl hadj2.1
      · exact hgt
    rw [SimpleGraph.Walk.isTrail_cons] at htrail
    exact huw.trans (ih hadj2 htrail.1 hwx)

private lemma treeGraph_isAcyclic {k : ℝ} (hk : 1 < k) : (treeGraph k).IsAcyclic := by
  intro v c hc
  cases c with
  | nil => exact hc.ne_nil rfl
  | @cons v w _ hadj p =>
    rcases lt_trichotomy v w with hvw | heq | hwv
    · exact lt_irrefl v (trail_up_strictMono hk hadj p hc.isTrail hvw)
    · exact hadj.1 heq
    · have hp_trail_fwd : p.IsTrail := by
        have ht := hc.isTrail
        rw [SimpleGraph.Walk.isTrail_cons] at ht
        exact ht.1
      have hp_trail : p.reverse.IsTrail := hp_trail_fwd.reverse
      cases hrev : p.reverse with
      | nil =>
        have hp_nil : p = SimpleGraph.Walk.nil := by
          have := congrArg SimpleGraph.Walk.reverse hrev
          simpa using this
        subst hp_nil
        exact hadj.1 rfl
      | @cons _ z _ hadj_rev q_rev =>
        rw [hrev] at hp_trail
        rcases lt_trichotomy v z with hvz | heq_z | hzv
        · have hv_lt_w : v < w := trail_up_strictMono hk hadj_rev q_rev hp_trail hvz
          omega
        · exact hadj_rev.1 heq_z
        · have hzw : z = w :=
            (treeGraph_eq_parent_of_adj_lt hk hadj_rev hzv).symm.trans
              (treeGraph_eq_parent_of_adj_lt hk hadj hwv)
          subst hzw
          have hnodup : p.support.Nodup := by
            simpa [SimpleGraph.Walk.support_cons] using hc.support_nodup
          have hnodup_rev : p.reverse.support.Nodup := by
            rw [SimpleGraph.Walk.support_reverse]
            exact List.nodup_reverse.mpr hnodup
          rw [hrev, SimpleGraph.Walk.support_cons] at hnodup_rev
          cases hq : q_rev with
          | nil =>
            have hp_len : p.length = 1 := by
              rw [← SimpleGraph.Walk.length_reverse, hrev, hq]
              simp
            have hlen := hc.three_le_length
            rw [SimpleGraph.Walk.length_cons, hp_len] at hlen
            omega
          | cons _ s_q =>
            rw [hq, SimpleGraph.Walk.support_cons] at hnodup_rev
            exact (List.nodup_cons.mp (List.nodup_cons.mp hnodup_rev).2).1
              (SimpleGraph.Walk.end_mem_support s_q)

/-- For every real $k > 1$, the $k$-descending graph `treeGraph k` on $\mathbb{N}$ is a tree
(`SimpleGraph.IsTree`). -/
theorem isTree_treeGraph {k : ℝ} (hk : 1 < k) : (treeGraph k).IsTree where
  connected := SimpleGraph.Connected.mk fun u v ↦
    (treeGraph_reachable_zero hk u).trans (treeGraph_reachable_zero hk v).symm
  isAcyclic := treeGraph_isAcyclic hk

/-- Vertex wrapper for the directed $k$-descending arborescence on $\mathbb{N}$. -/
@[ext]
structure TreeVertex (k : ℝ) where
  /-- Underlying natural-number node label. -/
  val : ℕ

/-- Directed quiver structure on `TreeVertex k` with an arrow from $\lfloor v / k \rfloor$ to each
positive node $v$. -/
instance instQuiverTreeVertex (k : ℝ) : Quiver (TreeVertex k) where
  Hom u v := PLift (v.val ≠ 0 ∧ parent k v.val = u.val)

/-- For every real $k > 1$, the directed $k$-descending graph with root `⟨0⟩` is a
`Quiver.Arborescence`. -/
@[instance_reducible]
noncomputable def arborescence_treeVertex {k : ℝ} (hk : 1 < k) :
    Quiver.Arborescence (TreeVertex k) :=
  Quiver.arborescenceMk ⟨0⟩ (fun v ↦ v.val)
    (fun _ b ⟨⟨hb₀, hpar⟩⟩ ↦ by
      rw [← hpar]
      exact parent_lt_self hk (Nat.pos_of_ne_zero hb₀))
    (fun a b _ ⟨⟨_, h₁⟩⟩ ⟨⟨_, h₂⟩⟩ ↦ by
      have hab : a = b := TreeVertex.ext (h₁.symm.trans h₂)
      cases hab
      exact ⟨rfl, HEq.rfl⟩)
    (fun b ↦ by
      rcases Nat.eq_zero_or_pos b.val with hb | hb
      · left
        exact TreeVertex.ext hb
      · right
        exact ⟨⟨parent k b.val⟩, ⟨⟨hb.ne', rfl⟩⟩⟩)

/-! ### Children and Child-Count (`def:child-count`, `rem:smallest-child`,
`rem:average-children`) -/

/-- The finite set of children of $n \in \mathbb{N}$ in the $k$-descending tree,
$\mathrm{children}(n) = \{c \in \mathbb{N} : \lfloor c / k \rfloor = n\}$. -/
noncomputable def children (k : ℝ) (n : ℕ) : Finset ℕ :=
  Finset.Ico ⌈(n : ℝ) * k⌉₊ ⌈((n + 1 : ℕ) : ℝ) * k⌉₊

theorem children_def (k : ℝ) (n : ℕ) :
    children k n = Finset.Ico ⌈(n : ℝ) * k⌉₊ ⌈((n + 1 : ℕ) : ℝ) * k⌉₊ :=
  rfl

theorem mem_children_iff {k : ℝ} (hk : 1 < k) (c n : ℕ) :
    c ∈ children k n ↔ parent k c = n := by
  have hk₀ : 0 < k := zero_lt_one.trans hk
  rw [children_def, Finset.mem_Ico, parent_eq_iff hk₀, Nat.ceil_le, Nat.lt_ceil]

theorem children_nonempty {k : ℝ} (hk : 1 < k) (n : ℕ) : (children k n).Nonempty := by
  rw [children_def, Finset.nonempty_Ico, Nat.lt_ceil]
  have hk₀ : 0 < k := zero_lt_one.trans hk
  have h1 : (⌈(n : ℝ) * k⌉₊ : ℝ) < (n : ℝ) * k + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg n) hk₀.le)
  have h2 : (n : ℝ) * k + 1 < ((n + 1 : ℕ) : ℝ) * k := by
    push_cast
    linarith
  exact h1.trans h2

theorem children_disjoint {k : ℝ} (hk : 1 < k) {m n : ℕ} (hmn : m ≠ n) :
    Disjoint (children k m) (children k n) := by
  rw [Finset.disjoint_left]
  intro c hcm hcn
  rw [mem_children_iff hk] at hcm hcn
  exact hmn (hcm.symm.trans hcn)

/-- The child-count $h(n) = |\mathrm{children}(n)|$ of a node $n \in \mathbb{N}$. -/
noncomputable def childCount (k : ℝ) (n : ℕ) : ℕ :=
  (children k n).card

theorem childCount_def (k : ℝ) (n : ℕ) : childCount k n = (children k n).card :=
  rfl

theorem childCount_eq_ceil_sub_ceil (k : ℝ) (n : ℕ) :
    childCount k n = ⌈((n + 1 : ℕ) : ℝ) * k⌉₊ - ⌈(n : ℝ) * k⌉₊ := by
  rw [childCount_def, children_def, Nat.card_Ico]

theorem childCount_pos {k : ℝ} (hk : 1 < k) (n : ℕ) : 0 < childCount k n :=
  Finset.card_pos.mpr (children_nonempty hk n)

/-- For every $n \in \mathbb{N}$ (and in particular every $n \in \mathbb{N}_+$), the smallest child
of $n$ is $\lceil n \cdot k \rceil$. -/
theorem smallest_child {k : ℝ} (hk : 1 < k) (n : ℕ) :
    (children k n).min' (children_nonempty hk n) = ⌈(n : ℝ) * k⌉₊ := by
  apply le_antisymm
  · apply Finset.min'_le
    rw [children_def, Finset.mem_Ico]
    refine ⟨le_rfl, ?_⟩
    have := children_nonempty hk n
    rw [children_def, Finset.nonempty_Ico] at this
    exact this
  · apply Finset.le_min'
    intro c hc
    rw [children_def, Finset.mem_Ico] at hc
    exact hc.1

theorem sum_childCount {k : ℝ} (hk : 1 < k) (N : ℕ) :
    ∑ n ∈ Finset.range N, childCount k n = ⌈(N : ℝ) * k⌉₊ := by
  have hk₀ : 0 < k := zero_lt_one.trans hk
  have hmono : Monotone (fun i : ℕ ↦ ⌈(i : ℝ) * k⌉₊) := by
    intro a b hab
    exact Nat.ceil_mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) hk₀.le)
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, childCount_eq_ceil_sub_ceil,
      Nat.add_sub_of_le (hmono (Nat.le_succ N))]

/-- The average child-count tends to $k$:
$\lim_{N \to \infty} \frac{1}{N} \sum_{n=0}^{N-1} h(n) = k$. -/
theorem average_childCount_tendsto {k : ℝ} (hk : 1 < k) :
    Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, (childCount k n : ℝ))
      atTop (𝓝 k) := by
  have hk₀ : 0 < k := zero_lt_one.trans hk
  have h_eq : (fun N : ℕ ↦ (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, (childCount k n : ℝ)) =ᶠ[atTop]
      (fun N : ℕ ↦ (⌈(N : ℝ) * k⌉₊ : ℝ) / (N : ℝ)) := by
    filter_upwards with N
    have hsum : (∑ n ∈ Finset.range N, (childCount k n : ℝ)) = (⌈(N : ℝ) * k⌉₊ : ℝ) := by
      exact_mod_cast sum_childCount hk N
    rw [hsum, one_div, inv_mul_eq_div]
  refine Tendsto.congr' h_eq.symm ?_
  have h_lower : ∀ᶠ N : ℕ in atTop, k ≤ (⌈(N : ℝ) * k⌉₊ : ℝ) / (N : ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [le_div_iff₀ hN', mul_comm]
    exact Nat.le_ceil ((N : ℝ) * k)
  have h_upper : ∀ᶠ N : ℕ in atTop, (⌈(N : ℝ) * k⌉₊ : ℝ) / (N : ℝ) ≤ k + 1 / (N : ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [div_le_iff₀ hN']
    have hceil : (⌈(N : ℝ) * k⌉₊ : ℝ) ≤ (N : ℝ) * k + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg hN'.le hk₀.le)).le
    calc
      (⌈(N : ℝ) * k⌉₊ : ℝ) ≤ (N : ℝ) * k + 1 := hceil
      _ = k * (N : ℝ) + (1 / (N : ℝ)) * (N : ℝ) := by
        rw [mul_comm (N : ℝ) k, one_div_mul_cancel hN'.ne']
      _ = (k + 1 / (N : ℝ)) * (N : ℝ) := by ring
  have h_lim_upper : Tendsto (fun N : ℕ ↦ k + 1 / (N : ℝ)) atTop (𝓝 k) := by
    simpa using tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_lim_upper h_lower h_upper

/-! ### Count Indicator and Child-Count Dichotomy (`def:child-count-ind`, `lem:child-count`) -/

/-- The count indicator $\{n \cdot k\} \in [0, 1)$ of $n \in \mathbb{N}$ in the $k$-tree. -/
noncomputable def countIndicator (k : ℝ) (n : ℕ) : ℝ :=
  Int.fract ((n : ℝ) * k)

theorem countIndicator_def (k : ℝ) (n : ℕ) : countIndicator k n = Int.fract ((n : ℝ) * k) :=
  rfl

theorem countIndicator_nonneg (k : ℝ) (n : ℕ) : 0 ≤ countIndicator k n :=
  Int.fract_nonneg _

theorem countIndicator_lt_one (k : ℝ) (n : ℕ) : countIndicator k n < 1 :=
  Int.fract_lt_one _

@[simp]
theorem countIndicator_zero (k : ℝ) : countIndicator k 0 = 0 := by
  simp [countIndicator]

/-- The floor-range $(0, 1 - \{k\}]$. -/
noncomputable def floorRange (k : ℝ) : Set ℝ :=
  Set.Ioc 0 (1 - Int.fract k)

/-- The ceil-range $\{0\} \cup (1 - \{k\}, 1)$ in $[0, 1)$. -/
noncomputable def ceilRange (k : ℝ) : Set ℝ :=
  insert 0 (Set.Ioo (1 - Int.fract k) 1)

/-- The half-open ceil-range $(1 - \{k\}, 1]$ used in the child-count indicator graph. -/
noncomputable def cciCeilRange (k : ℝ) : Set ℝ :=
  Set.Ioc (1 - Int.fract k) 1

theorem mem_floorRange_iff (k x : ℝ) : x ∈ floorRange k ↔ 0 < x ∧ x ≤ 1 - Int.fract k :=
  Iff.rfl

theorem mem_ceilRange_iff (k x : ℝ) :
    x ∈ ceilRange k ↔ x = 0 ∨ (1 - Int.fract k < x ∧ x < 1) :=
  Iff.rfl

theorem mem_cciCeilRange_iff (k x : ℝ) : x ∈ cciCeilRange k ↔ 1 - Int.fract k < x ∧ x ≤ 1 :=
  Iff.rfl

theorem countIndicator_not_mem_floorRange_iff (k : ℝ) (n : ℕ) :
    countIndicator k n ∉ floorRange k ↔ countIndicator k n ∈ ceilRange k := by
  rw [mem_floorRange_iff, mem_ceilRange_iff]
  have h0 : 0 ≤ countIndicator k n := countIndicator_nonneg k n
  have h1 : countIndicator k n < 1 := countIndicator_lt_one k n
  constructor
  · intro h
    rw [not_and_or, not_lt, not_le] at h
    rcases h with hle | hgt
    · exact Or.inl (le_antisymm hle h0)
    · exact Or.inr ⟨hgt, h1⟩
  · rintro (h0_eq | ⟨hgt, _⟩)
    · rw [h0_eq]
      simp
    · intro h
      linarith [h.2]

private lemma ceil_natCast_eq_int_ceil {x : ℝ} (hx : 0 ≤ x) : (⌈x⌉₊ : ℤ) = ⌈x⌉ :=
  Int.natCast_ceil_eq_ceil hx

private lemma floor_natCast_eq_int_floor {x : ℝ} (hx : 0 ≤ x) : (⌊x⌋₊ : ℤ) = ⌊x⌋ :=
  Int.natCast_floor_eq_floor hx

/-- For all $k > 1$ and $n \in \mathbb{N}$, $h(n) = \lfloor k \rfloor$ when
$\{n \cdot k\} \in (0, 1 - \{k\}]$, and $h(n) = \lceil k \rceil$ otherwise. -/
theorem childCount_eq_floor_or_ceil {k : ℝ} (hk : 1 < k) (n : ℕ) :
    (countIndicator k n ∈ floorRange k → childCount k n = ⌊k⌋₊) ∧
      (countIndicator k n ∉ floorRange k → childCount k n = ⌈k⌉₊) := by
  have hk₀ : 0 < k := zero_lt_one.trans hk
  have hnk_nonneg : 0 ≤ (n : ℝ) * k := mul_nonneg (Nat.cast_nonneg n) hk₀.le
  have hn1k_nonneg : 0 ≤ ((n + 1 : ℕ) : ℝ) * k := mul_nonneg (Nat.cast_nonneg _) hk₀.le
  have h_decomp : ((n + 1 : ℕ) : ℝ) * k =
      ((⌊(n : ℝ) * k⌋ + ⌊k⌋ : ℤ) : ℝ) + (Int.fract ((n : ℝ) * k) + Int.fract k) := by
    push_cast
    have h1 := Int.floor_add_fract ((n : ℝ) * k)
    have h2 := Int.floor_add_fract k
    linarith
  have h_nk_decomp : (n : ℝ) * k = (⌊(n : ℝ) * k⌋ : ℝ) + Int.fract ((n : ℝ) * k) :=
    (Int.floor_add_fract _).symm
  have h_ceil_nk : ⌈(n : ℝ) * k⌉ = ⌊(n : ℝ) * k⌋ + ⌈Int.fract ((n : ℝ) * k)⌉ := by
    conv_lhs => rw [h_nk_decomp]
    exact Int.ceil_intCast_add _ _
  have h_ceil_n1k : ⌈((n + 1 : ℕ) : ℝ) * k⌉ =
      (⌊(n : ℝ) * k⌋ + ⌊k⌋) + ⌈Int.fract ((n : ℝ) * k) + Int.fract k⌉ := by
    conv_lhs => rw [h_decomp]
    exact Int.ceil_intCast_add _ _
  have h_card_int : (childCount k n : ℤ) =
      ⌊k⌋ + ⌈Int.fract ((n : ℝ) * k) + Int.fract k⌉ - ⌈Int.fract ((n : ℝ) * k)⌉ := by
    rw [childCount_eq_ceil_sub_ceil, Nat.cast_sub (Nat.ceil_mono (by
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ n)) hk₀.le)),
      ceil_natCast_eq_int_ceil hn1k_nonneg, ceil_natCast_eq_int_ceil hnk_nonneg,
      h_ceil_n1k, h_ceil_nk]
    ring
  constructor
  · intro h_mem
    rcases h_mem with ⟨hx_pos, hx_le⟩
    rw [countIndicator_def] at hx_pos hx_le
    have hx_lt_one : Int.fract ((n : ℝ) * k) < 1 := Int.fract_lt_one _
    have hk_fract_nonneg : 0 ≤ Int.fract k := Int.fract_nonneg k
    have h_ceil_x : ⌈Int.fract ((n : ℝ) * k)⌉ = 1 := by
      rw [Int.ceil_eq_iff]
      constructor <;> norm_num <;> linarith
    have h_ceil_sum : ⌈Int.fract ((n : ℝ) * k) + Int.fract k⌉ = 1 := by
      rw [Int.ceil_eq_iff]
      constructor <;> norm_num <;> linarith
    have h_eq : (childCount k n : ℤ) = (⌊k⌋₊ : ℤ) := by
      rw [h_card_int, h_ceil_x, h_ceil_sum, floor_natCast_eq_int_floor hk₀.le]
      ring
    exact Nat.cast_injective h_eq
  · intro h_mem
    rw [countIndicator_def, mem_floorRange_iff, not_and_or, not_lt, not_le] at h_mem
    have h_ceil_k : (⌈k⌉₊ : ℤ) = ⌊k⌋ + ⌈Int.fract k⌉ := by
      rw [ceil_natCast_eq_int_ceil hk₀.le]
      conv_lhs => rw [← Int.floor_add_fract k]
      exact Int.ceil_intCast_add _ _
    rcases h_mem with hx_le_zero | hx_gt
    · have hx_zero : Int.fract ((n : ℝ) * k) = 0 :=
        le_antisymm hx_le_zero (Int.fract_nonneg _)
      have h_eq : (childCount k n : ℤ) = (⌈k⌉₊ : ℤ) := by
        rw [h_card_int, hx_zero, zero_add, Int.ceil_zero, sub_zero, h_ceil_k]
      exact Nat.cast_injective h_eq
    · have hx_lt_one : Int.fract ((n : ℝ) * k) < 1 := Int.fract_lt_one _
      have hk_lt_one : Int.fract k < 1 := Int.fract_lt_one k
      have hk_pos : 0 < Int.fract k := by linarith
      have h_ceil_x : ⌈Int.fract ((n : ℝ) * k)⌉ = 1 := by
        rw [Int.ceil_eq_iff]
        constructor <;> norm_num <;> linarith
      have h_ceil_sum : ⌈Int.fract ((n : ℝ) * k) + Int.fract k⌉ = 2 := by
        rw [Int.ceil_eq_iff]
        constructor <;> norm_num <;> linarith
      have h_ceil_fk : ⌈Int.fract k⌉ = 1 := by
        rw [Int.ceil_eq_iff]
        constructor <;> norm_num <;> linarith
      have h_eq : (childCount k n : ℤ) = (⌈k⌉₊ : ℤ) := by
        rw [h_card_int, h_ceil_x, h_ceil_sum, h_ceil_k, h_ceil_fk]
        ring
      exact Nat.cast_injective h_eq

/-! ### Complete $k$-ary Trees and Rhythmic Trees (`def:k-ary-tree`, `def:rhythm`,
`def:rhythm-tree`) -/

/-- A rooted tree `(G, root)` is a *complete $k$-ary tree* when every vertex has finitely many
children and exact child-count $k$. -/
def IsCompleteKAryTree {V : Type*} (G : SimpleGraph V) (root : V) (k : ℕ) : Prop :=
  ∃ hG : G.IsTree, ∀ v : V, (hG.children root v).Finite ∧ (hG.children root v).ncard = k

theorem isCompleteKAryTree_def {V : Type*} (G : SimpleGraph V) (root : V) (k : ℕ) :
    IsCompleteKAryTree G root k =
      (∃ hG : G.IsTree, ∀ v : V, (hG.children root v).Finite ∧ (hG.children root v).ncard = k) :=
  rfl

theorem isCompleteKAryTree_iff {V : Type*} (G : SimpleGraph V) (root : V) (k : ℕ) :
    IsCompleteKAryTree G root k ↔
      ∃ hG : G.IsTree, ∀ v : V, (hG.children root v).Finite ∧ (hG.children root v).ncard = k :=
  Iff.rfl

/-- Every complete $k$-ary tree is a rooted $k$-ary tree. -/
theorem IsCompleteKAryTree.isRootedKaryTree {V : Type*} {G : SimpleGraph V} {root : V} {k : ℕ}
    (h : IsCompleteKAryTree G root k) : G.IsRootedKaryTree root k := by
  rcases h with ⟨hG, hchild⟩
  exact SimpleGraph.isRootedKaryTree_iff.mpr ⟨hG, fun v ↦ ⟨(hchild v).1, (hchild v).2.le⟩⟩

private lemma walk_end_mem_support_tail {V : Type*} {G : SimpleGraph V} {a b : V}
    (w : G.Walk a b) (hab : a ≠ b) : b ∈ w.support.tail := by
  cases w with
  | nil => exact absurd rfl hab
  | cons _ r =>
    rw [SimpleGraph.Walk.support_cons, List.tail_cons]
    exact SimpleGraph.Walk.end_mem_support r

private lemma path_from_zero_not_mem_drop {k : ℝ} (hk : 1 < k) {n : ℕ}
    (q : (treeGraph k).Walk 0 (parent k n)) (hq : q.IsPath) (hn : n ≠ 0) :
    n ∉ q.support := by
  intro hmem
  have hlt : parent k n < n := parent_lt_self hk (Nat.pos_of_ne_zero hn)
  have h_app := SimpleGraph.Walk.take_spec q hmem
  have h_take_path : (q.takeUntil n hmem).IsPath := hq.takeUntil hmem
  have h_parent_in_take : parent k n ∈ (q.takeUntil n hmem).support := by
    cases hrev : (q.takeUntil n hmem).reverse with
    | nil =>
      have hlen := congrArg SimpleGraph.Walk.length hrev
      rw [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_nil] at hlen
      exact absurd (SimpleGraph.Walk.eq_of_length_eq_zero hlen).symm hn
    | @cons _ y _ hadj_t r_t =>
      have h_rev_trail : (SimpleGraph.Walk.cons hadj_t r_t).IsTrail := by
        rw [← hrev]
        exact h_take_path.reverse.isTrail
      rcases lt_trichotomy n y with hny | heq_y | hyn
      · exact absurd (trail_up_strictMono hk hadj_t r_t h_rev_trail hny) (Nat.not_lt_zero n)
      · exact absurd heq_y hadj_t.1
      · have hyp : y = parent k n := (treeGraph_eq_parent_of_adj_lt hk hadj_t hyn).symm
        subst hyp
        have hmem_rev : parent k n ∈ (q.takeUntil n hmem).reverse.support := by
          rw [hrev, SimpleGraph.Walk.support_cons]
          simp
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hmem_rev
        exact hmem_rev
  have h_parent_in_drop_tail : parent k n ∈ (q.dropUntil n hmem).support.tail :=
    walk_end_mem_support_tail (q.dropUntil n hmem) hlt.ne'
  have h_supp_append : q.support =
      (q.takeUntil n hmem).support ++ (q.dropUntil n hmem).support.tail := by
    conv_lhs => rw [← h_app]
    exact SimpleGraph.Walk.support_append _ _
  have hnodup := hq.support_nodup
  rw [h_supp_append, List.nodup_append] at hnodup
  exact hnodup.2.2 (parent k n) h_parent_in_take (parent k n) h_parent_in_drop_tail rfl

private lemma treeGraph_dist_zero {k : ℝ} (hk : 1 < k) (n : ℕ) :
    (treeGraph k).dist 0 n = if n = 0 then 0 else (treeGraph k).dist 0 (parent k n) + 1 := by
  split_ifs with hn
  · subst hn
    simp
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    have hlt : parent k n < n := parent_lt_self hk hpos
    have hadj : (treeGraph k).Adj (parent k n) n := ⟨hlt.ne, Or.inr rfl⟩
    have htree := isTree_treeGraph hk
    obtain ⟨p, hp, hp_uniq⟩ := htree.existsUnique_path 0 n
    obtain ⟨q, hq, hq_uniq⟩ := htree.existsUnique_path 0 (parent k n)
    have hq_len : q.length = (treeGraph k).dist 0 (parent k n) := by
      obtain ⟨r, hr_len⟩ := (htree.connected 0 (parent k n)).exists_walk_length_eq_dist
      have hr_path : r.IsPath := SimpleGraph.Walk.isPath_of_length_eq_dist r hr_len
      rw [← hq_uniq r hr_path, hr_len]
    have hp_len : p.length = (treeGraph k).dist 0 n := by
      obtain ⟨r, hr_len⟩ := (htree.connected 0 n).exists_walk_length_eq_dist
      have hr_path : r.IsPath := SimpleGraph.Walk.isPath_of_length_eq_dist r hr_len
      rw [← hp_uniq r hr_path, hr_len]
    have h_not_mem : n ∉ q.support := path_from_zero_not_mem_drop hk q hq hn
    have hconcat_path : (q.concat hadj).IsPath := hq.concat h_not_mem hadj
    have hp_eq : p = (q.concat hadj).copy rfl rfl :=
      (hp_uniq (q.concat hadj) hconcat_path).symm
    rw [← hp_len, ← hq_len, hp_eq, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_concat]

private lemma isChild_treeGraph_iff {k : ℝ} (hk : 1 < k) (v w : ℕ) :
    (isTree_treeGraph hk).IsChild 0 v w ↔ w ≠ 0 ∧ parent k w = v := by
  rw [(isTree_treeGraph hk).isChild_iff_adj_and_dist_eq]
  constructor
  · rintro ⟨hadj, hdist⟩
    rcases eq_or_ne w 0 with rfl | hw₀
    · simp only [SimpleGraph.dist_self] at hdist
      omega
    · refine ⟨hw₀, ?_⟩
      rcases hadj.2 with hv | hw
      · exfalso
        rcases eq_or_ne v 0 with rfl | hv₀
        · simp only [parent_zero] at hv
          exact hw₀ hv.symm
        · have hv_dist := treeGraph_dist_zero hk v
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hv₀), hv] at hv_dist
          omega
      · exact hw
  · rintro ⟨hw₀, hpar⟩
    have hadj : (treeGraph k).Adj v w := by
      refine ⟨?_, Or.inr hpar⟩
      intro hvw
      subst hvw
      exact (parent_lt_self hk (Nat.pos_of_ne_zero hw₀)).ne hpar
    refine ⟨hadj, ?_⟩
    have hw_dist := treeGraph_dist_zero hk w
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hw₀), hpar] at hw_dist
    exact hw_dist

private lemma children_treeGraph_eq {k : ℝ} (hk : 1 < k) (v : ℕ) :
    (isTree_treeGraph hk).children 0 v = ↑(children k v \ {0}) := by
  ext w
  simp only [SimpleGraph.IsTree.mem_children_iff, isChild_treeGraph_iff hk, Finset.mem_coe,
    Finset.mem_sdiff, Finset.mem_singleton, mem_children_iff hk, and_comm]

private lemma treeParent_treeGraph_eq {k : ℝ} (hk : 1 < k) (n : ℕ) :
    (isTree_treeGraph hk).treeParent 0 n = parent k n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [(isTree_treeGraph hk).treeParent_root, parent_zero]
  · rw [(isTree_treeGraph hk).treeParent_eq_iff hn, isChild_treeGraph_iff hk]
    exact ⟨hn, rfl⟩

private lemma childCount_natCast (k n : ℕ) : childCount (k : ℝ) n = k := by
  rw [childCount_eq_ceil_sub_ceil]
  have h1 : ⌈((n + 1 : ℕ) : ℝ) * (k : ℝ)⌉₊ = (n + 1) * k := by
    exact_mod_cast Nat.ceil_natCast ((n + 1) * k)
  have h2 : ⌈(n : ℝ) * (k : ℝ)⌉₊ = n * k := by
    exact_mod_cast Nat.ceil_natCast (n * k)
  rw [h1, h2, Nat.add_one_mul, Nat.add_sub_cancel_left]

/-- For an integer $k \ge 2$, the $k$-descending tree `treeGraph k` rooted at $0$ is a rooted
$k$-ary tree in which root $0$ has $k - 1$ graph children (so the full loopless graph at root $0$
is not a complete $k$-ary tree), every positive node $v \ge 1$ has finitely many graph children
with exact count $k$, and the algebraic child-count $h(n) = |\mathrm{children}(n)|$ equals $k$ for
every $n \in \mathbb{N}$. -/
theorem isKAryTree_treeGraph {k : ℕ} (hk : 2 ≤ k) :
    (treeGraph (k : ℝ)).IsRootedKaryTree 0 k ∧
      ((isTree_treeGraph
        ((Nat.one_lt_cast (α := ℝ)).mpr (Nat.one_lt_two.trans_le hk))).children 0 0).ncard =
          k - 1 ∧
      ¬ IsCompleteKAryTree (treeGraph (k : ℝ)) 0 k ∧
      (∀ v : ℕ, 0 < v →
        ((isTree_treeGraph
          ((Nat.one_lt_cast (α := ℝ)).mpr (Nat.one_lt_two.trans_le hk))).children 0 v).Finite ∧
          ((isTree_treeGraph
            ((Nat.one_lt_cast (α := ℝ)).mpr (Nat.one_lt_two.trans_le hk))).children 0 v).ncard =
              k) ∧
      (∀ n : ℕ, childCount (k : ℝ) n = k) := by
  have hk_real : (1 : ℝ) < (k : ℝ) := (Nat.one_lt_cast (α := ℝ)).mpr (Nat.one_lt_two.trans_le hk)
  let hG := isTree_treeGraph hk_real
  have hfin : ∀ v : ℕ, (hG.children 0 v).Finite := fun v ↦ by
    rw [children_treeGraph_eq hk_real v]
    exact Finset.finite_toSet _
  have hcard_zero : (hG.children 0 0).ncard = k - 1 := by
    rw [children_treeGraph_eq hk_real 0, Set.ncard_coe_finset]
    have h0_mem : (0 : ℕ) ∈ children (k : ℝ) 0 := by
      rw [mem_children_iff hk_real, parent_zero]
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr h0_mem),
      Finset.card_singleton, ← childCount_def, childCount_natCast k 0]
  have hcard_pos : ∀ v : ℕ, 0 < v → (hG.children 0 v).ncard = k := fun v hv ↦ by
    rw [children_treeGraph_eq hk_real v, Set.ncard_coe_finset]
    have h0_not_mem : (0 : ℕ) ∉ children (k : ℝ) v := by
      rw [mem_children_iff hk_real, parent_zero]
      exact hv.ne
    rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem h0_not_mem,
      ← childCount_def, childCount_natCast k v]
  refine ⟨SimpleGraph.isRootedKaryTree_iff.mpr ⟨hG, fun v ↦ ⟨hfin v, ?_⟩⟩,
    hcard_zero, ?_, fun v hv ↦ ⟨hfin v, hcard_pos v hv⟩, childCount_natCast k⟩
  · rcases Nat.eq_zero_or_pos v with rfl | hv
    · rw [hcard_zero]
      omega
    · rw [hcard_pos v hv]
  · rintro ⟨_, hchild⟩
    have h0 : (hG.children 0 0).ncard = k := (hchild 0).2
    rw [hcard_zero] at h0
    omega

private lemma mem_sector_one_iff {k : ℝ} (hk : 1 < k) (n : ℕ) :
    n ∈ (isTree_treeGraph hk).sector 0 1 ↔
      n ≠ 0 ∧ (n = 1 ∨ parent k n ∈ (isTree_treeGraph hk).sector 0 1) := by
  let hG := isTree_treeGraph hk
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hG.mem_sector_iff, hG.isAncestor_root_iff]
  · simp only [hn, ne_eq, not_false_eq_true, true_and]
    rw [hG.mem_sector_iff, hG.mem_sector_iff,
      hG.isAncestor_iff_eq_or_isAncestor_treeParent hn,
      treeParent_treeGraph_eq hk n, eq_comm (a := (1 : ℕ))]

private lemma isTree_induce_sector_one {k : ℝ} (hk : 1 < k) :
    ((treeGraph k).induce ((isTree_treeGraph hk).sector 0 1)).IsTree := by
  let hG := isTree_treeGraph hk
  let S := hG.sector 0 1
  let r₁ : S := ⟨1, hG.self_mem_sector 0 1⟩
  have hreach : ∀ n : ℕ, ∀ hn : n ∈ S,
      ((treeGraph k).induce S).Reachable ⟨n, hn⟩ r₁ := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      obtain ⟨hn₀, rfl | hp_mem⟩ := (mem_sector_one_iff hk n).mp hn
      · exact SimpleGraph.Reachable.refl r₁
      · have hlt : parent k n < n := parent_lt_self hk (Nat.pos_of_ne_zero hn₀)
        have hadj : ((treeGraph k).induce S).Adj ⟨n, hn⟩ ⟨parent k n, hp_mem⟩ := by
          rw [SimpleGraph.induce_adj]
          exact ⟨hlt.ne', Or.inl rfl⟩
        exact hadj.reachable.trans (ih (parent k n) hlt hp_mem)
  exact
    { connected :=
        { preconnected := fun u v ↦ (hreach u.1 u.2).trans (hreach v.1 v.2).symm
          nonempty := ⟨r₁⟩ }
      isAcyclic := hG.isAcyclic.induce S }

private lemma dist_induce_of_isTree {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    {S : Set V} (hS : (G.induce S).IsTree) (x y : S) :
    (G.induce S).dist x y = G.dist x.1 y.1 := by
  let emb : G.induce S ↪g G := SimpleGraph.Embedding.induce S
  let p := hS.uniquePath x y
  have hp_map : (p.map emb.toHom).IsPath :=
    (hS.uniquePath_isPath x y).map emb.injective
  have heq : p.map emb.toHom = hG.uniquePath x.1 y.1 :=
    hG.uniquePath_eq_of_isPath hp_map
  calc
    (G.induce S).dist x y = p.length := (hS.uniquePath_length_eq_dist x y).symm
    _ = (p.map emb.toHom).length := (SimpleGraph.Walk.length_map emb.toHom p).symm
    _ = (hG.uniquePath x.1 y.1).length := congrArg SimpleGraph.Walk.length heq
    _ = G.dist x.1 y.1 := hG.uniquePath_length_eq_dist x.1 y.1

private lemma image_val_children_sector_one {k : ℝ} (hk : 1 < k)
    (u : (isTree_treeGraph hk).sector 0 1) :
    Subtype.val ''
      ((isTree_induce_sector_one hk).children
        ⟨1, (isTree_treeGraph hk).self_mem_sector 0 1⟩ u) =
      (children k u.1 : Set ℕ) := by
  let hG := isTree_treeGraph hk
  let hS := isTree_induce_sector_one hk
  have hu_ne : u.1 ≠ 0 := ((mem_sector_one_iff hk u.1).mp u.2).1
  have hu_dist : (treeGraph k).dist 0 1 + (treeGraph k).dist 1 u.1 = (treeGraph k).dist 0 u.1 :=
    hG.isAncestor_iff_dist_add_dist_eq.mp (hG.mem_sector_iff.mp u.2)
  ext c
  simp only [Set.mem_image, SimpleGraph.IsTree.mem_children_iff, Finset.mem_coe,
    mem_children_iff hk]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hw_dist :
        (treeGraph k).dist 0 1 + (treeGraph k).dist 1 w.1 = (treeGraph k).dist 0 w.1 :=
      hG.isAncestor_iff_dist_add_dist_eq.mp (hG.mem_sector_iff.mp w.2)
    rw [hS.isChild_iff_adj_and_dist_eq, SimpleGraph.induce_adj,
      dist_induce_of_isTree hG hS, dist_induce_of_isTree hG hS] at hw
    dsimp only at hw
    have hchild : hG.IsChild 0 u.1 w.1 :=
      hG.isChild_iff_adj_and_dist_eq.mpr ⟨hw.1, by omega⟩
    exact ((isChild_treeGraph_iff hk u.1 w.1).mp hchild).2
  · intro hpar
    have hc₀ : c ≠ 0 := by
      rintro rfl
      rw [parent_zero] at hpar
      exact hu_ne hpar.symm
    have hc_mem : c ∈ hG.sector 0 1 := by
      refine (mem_sector_one_iff hk c).mpr ⟨hc₀, Or.inr ?_⟩
      rw [hpar]
      exact u.2
    let w : hG.sector 0 1 := ⟨c, hc_mem⟩
    have hw_dist :
        (treeGraph k).dist 0 1 + (treeGraph k).dist 1 w.1 = (treeGraph k).dist 0 w.1 :=
      hG.isAncestor_iff_dist_add_dist_eq.mp (hG.mem_sector_iff.mp w.2)
    have hchild : hG.IsChild 0 u.1 w.1 :=
      (isChild_treeGraph_iff hk u.1 w.1).mpr ⟨hc₀, hpar⟩
    obtain ⟨hadj, hdist⟩ := hG.isChild_iff_adj_and_dist_eq.mp hchild
    refine ⟨w, ?_, rfl⟩
    rw [hS.isChild_iff_adj_and_dist_eq, SimpleGraph.induce_adj,
      dist_induce_of_isTree hG hS, dist_induce_of_isTree hG hS]
    dsimp only
    exact ⟨hadj, by omega⟩

/-- For an integer $k \ge 2$, the subtree of `treeGraph k` induced on the sector of descendants of
node $1$ (with respect to root $0$), rooted at $1$, is an infinite complete $k$-ary tree in which
every vertex has exact child-count $k$. -/
theorem isCompleteKAryTree_sector_one {k : ℕ} (hk : 2 ≤ k) :
    IsCompleteKAryTree
      ((treeGraph (k : ℝ)).induce
        ((isTree_treeGraph
          ((Nat.one_lt_cast (α := ℝ)).mpr (Nat.one_lt_two.trans_le hk))).sector 0 1))
      ⟨1, (isTree_treeGraph
        ((Nat.one_lt_cast (α := ℝ)).mpr (Nat.one_lt_two.trans_le hk))).self_mem_sector 0 1⟩
      k := by
  have hk_real : (1 : ℝ) < (k : ℝ) := (Nat.one_lt_cast (α := ℝ)).mpr (Nat.one_lt_two.trans_le hk)
  refine ⟨isTree_induce_sector_one hk_real, fun u ↦ ?_⟩
  have himg := image_val_children_sector_one hk_real u
  refine ⟨(Set.finite_image_iff Subtype.val_injective.injOn).mp ?_, ?_⟩
  · rw [himg]
    exact Finset.finite_toSet _
  · rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg,
      Set.ncard_coe_finset, ← childCount_def, childCount_natCast k u.1]

/-- A valid rhythm of directing parameter $(q, p)$. -/
structure Rhythm where
  /-- Period length $q \ge 1$. -/
  q : ℕ
  /-- Sum of child counts $p > q$. -/
  p : ℕ
  /-- Positivity $q \ge 1$. -/
  hq : 1 ≤ q
  /-- Growth condition $p > q$. -/
  hpq : q < p
  /-- Tuple $(r_0, \dots, r_{q-1})$ of non-negative integers. -/
  notes : Fin q → ℕ
  /-- Total sum $\sum_{i=0}^{q-1} r_i = p$. -/
  sum_eq : ∑ i : Fin q, notes i = p
  /-- Prefix validity $\sum_{i=0}^{j} r_i > j + 1$ for every $j \in \{0, \dots, q-1\}$. -/
  valid : ∀ j : Fin q, j.1 + 1 < ∑ i ∈ Finset.univ.filter (· ≤ j), notes i

/-- The rational growth rate $p / q$ of a rhythm. -/
def Rhythm.growthRate (r : Rhythm) : ℚ :=
  (r.p : ℚ) / (r.q : ℚ)

theorem Rhythm.growthRate_def (r : Rhythm) : r.growthRate = (r.p : ℚ) / (r.q : ℚ) :=
  rfl

/-- Cumulative note sum $\sum_{i=0}^{n-1} r_{i \bmod q}$ giving the starting index of the children
of node $n$ in the rhythmic tree $\mathcal{I}_r$. -/
def rhythmicStart (r : Rhythm) (n : ℕ) : ℕ :=
  have hq_pos : 0 < r.q := Nat.pos_of_ne_zero (Nat.ne_of_gt r.hq)
  ∑ i ∈ Finset.range n, r.notes ⟨i % r.q, Nat.mod_lt i hq_pos⟩

theorem rhythmicStart_def (r : Rhythm) (n : ℕ) :
    rhythmicStart r n =
      ∑ i ∈ Finset.range n,
        r.notes ⟨i % r.q, Nat.mod_lt i (Nat.pos_of_ne_zero (Nat.ne_of_gt r.hq))⟩ :=
  rfl

/-- The set of children of node $n \in \mathbb{N}$ in the rhythmic tree $\mathcal{I}_r$ generated
by a valid rhythm $r$. -/
def rhythmicChildren (r : Rhythm) (n : ℕ) : Finset ℕ :=
  if n = 0 then Finset.Ico 1 (rhythmicStart r 1)
  else Finset.Ico (rhythmicStart r n) (rhythmicStart r (n + 1))

theorem rhythmicChildren_def (r : Rhythm) (n : ℕ) :
    rhythmicChildren r n =
      if n = 0 then Finset.Ico 1 (rhythmicStart r 1)
      else Finset.Ico (rhythmicStart r n) (rhythmicStart r (n + 1)) :=
  rfl

private lemma childCount_rat_periodic {p q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    childCount ((p : ℝ) / (q : ℝ)) (n + q) = childCount ((p : ℝ) / (q : ℝ)) n := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have h_shift : ∀ m : ℕ, ⌈((m + q : ℕ) : ℝ) * ((p : ℝ) / (q : ℝ))⌉₊ =
      ⌈(m : ℝ) * ((p : ℝ) / (q : ℝ))⌉₊ + p := by
    intro m
    have hm_nonneg : 0 ≤ (m : ℝ) * ((p : ℝ) / (q : ℝ)) := by positivity
    have h_eq : ((m + q : ℕ) : ℝ) * ((p : ℝ) / (q : ℝ)) =
        (m : ℝ) * ((p : ℝ) / (q : ℝ)) + (p : ℝ) := by
      push_cast
      field_simp [hq_pos.ne']
    apply Nat.cast_injective (R := ℤ)
    rw [Int.natCast_ceil_eq_ceil (by positivity), h_eq, Int.ceil_add_natCast,
      Nat.cast_add, Int.natCast_ceil_eq_ceil hm_nonneg]
  rw [childCount_eq_ceil_sub_ceil, childCount_eq_ceil_sub_ceil]
  have h1 : ((n + q + 1 : ℕ) : ℝ) = ((n + 1 + q : ℕ) : ℝ) := by norm_cast; omega
  rw [h1, h_shift (n + 1), h_shift n]
  omega

private lemma childCount_rat_mod {p q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    childCount ((p : ℝ) / (q : ℝ)) n = childCount ((p : ℝ) / (q : ℝ)) (n % q) := by
  have hq₀ : 0 < q := by omega
  have hdiv : n % q + q * (n / q) = n := Nat.mod_add_div n q
  conv_lhs => rw [← hdiv]
  generalize n / q = t
  induction t with
  | zero => simp
  | succ t ih =>
    have h_step : n % q + q * (t + 1) = (n % q + q * t) + q := by ring
    rw [h_step, childCount_rat_periodic hq, ih]

/-- For any rational growth rate $k = p / q > 1$ ($p, q \in \mathbb{N}$, $1 \le q < p$), the
$k$-descending tree coincides with the rhythmic tree $\mathcal{I}_r$ generated by the valid
rhythm $r_i = h_k(i)$ ($0 \le i < q$). -/
theorem isRhythmicTree_of_rat {p q : ℕ} (hq : 1 ≤ q) (hpq : q < p) :
    ∃ r : Rhythm, r.q = q ∧ r.p = p ∧ r.growthRate = (p : ℚ) / (q : ℚ) ∧
      (∀ n : ℕ, (if n = 0 then children ((p : ℝ) / (q : ℝ)) 0 \ {0}
        else children ((p : ℝ) / (q : ℝ)) n) = rhythmicChildren r n) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_gt_one : (1 : ℝ) < (p : ℝ) / (q : ℝ) := by
    rw [one_lt_div hq_pos]
    exact Nat.cast_lt.mpr hpq
  have h_sum_q : ∑ i : Fin q, childCount ((p : ℝ) / (q : ℝ)) i.1 = p := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ childCount ((p : ℝ) / (q : ℝ)) i) q,
      sum_childCount hk_gt_one q]
    have h_qp : (q : ℝ) * ((p : ℝ) / (q : ℝ)) = (p : ℝ) := by field_simp [hq_pos.ne']
    rw [h_qp, Nat.ceil_natCast]
  let r : Rhythm :=
    { q := q
      p := p
      hq := hq
      hpq := hpq
      notes := fun i ↦ childCount ((p : ℝ) / (q : ℝ)) i.1
      sum_eq := h_sum_q
      valid := fun j ↦ by
        have h_bij : ∑ i ∈ Finset.univ.filter (· ≤ j), childCount ((p : ℝ) / (q : ℝ)) i.1 =
            ∑ i ∈ Finset.range (j.1 + 1), childCount ((p : ℝ) / (q : ℝ)) i := by
          refine Finset.sum_bij (fun (i : Fin q) _ ↦ i.1) ?_ ?_ ?_ ?_
          · intro i hi
            rw [Finset.mem_filter] at hi
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le hi.2)
          · intro a _ b _ hab
            exact Fin.ext hab
          · intro b hb
            rw [Finset.mem_range] at hb
            refine ⟨⟨b, by omega⟩, ?_, rfl⟩
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp hb⟩
          · intro _ _
            rfl
        rw [h_bij, sum_childCount hk_gt_one (j.1 + 1), Nat.lt_ceil]
        push_cast
        have hj1 : (0 : ℝ) < (j.1 : ℝ) + 1 := by positivity
        exact lt_mul_of_one_lt_right hj1 hk_gt_one }
  refine ⟨r, rfl, rfl, rfl, fun n ↦ ?_⟩
  have h_start : ∀ m : ℕ, rhythmicStart r m = ⌈(m : ℝ) * ((p : ℝ) / (q : ℝ))⌉₊ := by
    intro m
    rw [rhythmicStart, ← sum_childCount hk_gt_one m]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (childCount_rat_mod hq i).symm
  rcases eq_or_ne n 0 with rfl | hn₀
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      rhythmicChildren, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, h_start 1, children_def]
    have h0_eq : ⌈((0 : ℕ) : ℝ) * ((p : ℝ) / (q : ℝ))⌉₊ = 0 := by simp
    have h1_eq : ⌈((0 + 1 : ℕ) : ℝ) * ((p : ℝ) / (q : ℝ))⌉₊ = ⌈(p : ℝ) / (q : ℝ)⌉₊ := by simp
    rw [h0_eq, h1_eq]
    ext c
    simp only [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_singleton]
    omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn₀),
      rhythmicChildren, ite_eq_right_iff.mpr (fun h ↦ absurd h hn₀),
      h_start n, h_start (n + 1), children_def]

/-! ### $k$-Ascending Trees (`def:k-asc-tree`) -/

/-- The parent map $n \mapsto \lceil n / k \rceil$ of the $k$-ascending tree. -/
noncomputable def ascParent (k : ℝ) (n : ℕ) : ℕ :=
  ⌈(n : ℝ) / k⌉₊

theorem ascParent_def (k : ℝ) (n : ℕ) : ascParent k n = ⌈(n : ℝ) / k⌉₊ :=
  rfl

@[simp]
theorem ascParent_zero (k : ℝ) : ascParent k 0 = 0 := by
  simp [ascParent]

/-- For every $k > 1$, $\mathrm{ascParent}_k(1) = 1$, so $0$ is not the unique fixed point of the
$k$-ascending parent map. -/
theorem ascParent_one {k : ℝ} (hk : 1 < k) : ascParent k 1 = 1 := by
  rw [ascParent_def, Nat.cast_one, Nat.ceil_eq_iff one_ne_zero]
  have hk₀ : 0 < k := zero_lt_one.trans hk
  norm_num
  exact ⟨by positivity, inv_le_one_iff₀.mpr (Or.inr hk.le)⟩

/-- For $k > 1$, a node $n \in \mathbb{N}$ is a fixed point of the $k$-ascending parent map if
and only if $n (k - 1) < k$. -/
theorem ascParent_eq_self_iff {k : ℝ} (hk : 1 < k) (n : ℕ) :
    ascParent k n = n ↔ (n : ℝ) * (k - 1) < k := by
  have hk₀ : 0 < k := zero_lt_one.trans hk
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hk₀]
  · rw [ascParent_def, Nat.ceil_eq_iff hn.ne', div_le_iff₀ hk₀, Nat.cast_pred hn,
      lt_div_iff₀ hk₀]
    constructor
    · rintro ⟨h1, _⟩
      linarith
    · intro h
      refine ⟨by linarith, ?_⟩
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith

end Papers.arxiv_2302_05470
