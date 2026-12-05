module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muzaffar M. Rahmatullaev, Obid Sh.
   Karshiboev, "The phase transition for the three-state SOS model with one-level competing
   interactions on the binary tree", arXiv:2307.02235 (v1), https://arxiv.org/abs/2307.02235.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Fin.Basic

import Mathlib.Tactic.NormNum

/-!
# Semi-Infinite Cayley Tree and One-Level Second Nearest-Neighbors

This module formalizes the graph geometry and three-state SOS spin space from Section 2
(`\label{defin}`, Figure 1) of Muzaffar M. Rahmatullaev and Obid Sh. Karshiboev, *The phase
transition for the three-state SOS model with one-level competing interactions on the binary tree*
(`arXiv:2307.02235v1`):

1. **Semi-infinite Cayley tree and `SimpleGraph.IsTree` verification**:
   Vertices `SemiInfiniteCayleyVertex k := List (Fin k)` of the rooted $k$-ary tree (with
   `BinaryTreeVertex := SemiInfiniteCayleyVertex 2`), root `cayleyRoot`, depth `vertexDepth`,
   spheres `sphere` ($W_n$), balls `ball` ($V_n$), direct successors `directSuccessors` ($S(x)$),
   nearest-neighbor adjacency `IsNearestNeighbor`, the canonical `SimpleGraph` instance
   `cayleyGraph`, proofs that `cayleyGraph k` is a tree (`isTree_cayleyGraph`) whose root has
   degree $k$ and non-root vertices have degree $k + 1$, and exact identification of `treeDist`
   with `(cayleyGraph k).dist` (`dist_cayleyGraph_eq_treeDist`).
2. **Second nearest-neighbors and spin space**:
   Partition of second nearest-neighbors (`d(x, y) = 2`) into prolonged
   (`IsProlongedSecondNeighbor`, `|x| ≠ |y|`) and one-level (`IsOneLevelSecondNeighbor`,
   `|x| = |y|`), the sibling characterization `isOneLevelSecondNeighbor_iff_siblings`, finite
   neighborhoods `finsetNeighbors` and `finsetOneLevelNeighbors`, the three-state SOS spin space
   `SOSState := Fin 3`, and absolute spin difference `spinDiff`.

## Main declarations

- `SemiInfiniteCayleyVertex`, `BinaryTreeVertex`, `cayleyRoot`, `vertexDepth`, `sphere`, `ball`,
  `directSuccessors`, `IsNearestNeighbor`, `finsetNeighbors`, `cayleyGraph`, `isTree_cayleyGraph`,
  `degree_cayleyGraph_root`, `degree_cayleyGraph_cons`, `treeDist`,
  `dist_cayleyGraph_eq_treeDist`.
- `IsSecondNeighbor`, `IsProlongedSecondNeighbor`, `IsOneLevelSecondNeighbor`,
  `isOneLevelSecondNeighbor_iff_siblings`, `finsetOneLevelNeighbors`, `SOSState`, `spinDiff`.

## Source correspondence

- Section 2 (`\label{defin}`, Figure 1): `SemiInfiniteCayleyVertex`, `cayleyRoot`, `vertexDepth`,
  `sphere`, `ball`, `directSuccessors`, `IsNearestNeighbor`, `cayleyGraph`, `isTree_cayleyGraph`,
  `degree_cayleyGraph_root`, `degree_cayleyGraph_cons`, `treeDist`,
  `dist_cayleyGraph_eq_treeDist`, `IsSecondNeighbor`, `IsProlongedSecondNeighbor`,
  `IsOneLevelSecondNeighbor`, `SOSState`, `spinDiff`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2307_02235

open Finset

/-! ### Section 2: Semi-infinite Cayley tree and one-level second nearest-neighbors -/

section TreeGeometry

public section

/-- Vertices of the semi-infinite Cayley tree of order `k` (the rooted `k`-ary tree), encoded as
finite words in `Fin k` read from child to root (`[]` is the root `x⁰`). -/
abbrev SemiInfiniteCayleyVertex (k : ℕ) := List (Fin k)

/-- Vertices of the semi-infinite binary tree (`k = 2`). -/
abbrev BinaryTreeVertex := SemiInfiniteCayleyVertex 2

/-- The root vertex `x⁰` of the semi-infinite Cayley tree. -/
@[expose] def cayleyRoot (k : ℕ) : SemiInfiniteCayleyVertex k := []

/-- Defining formula for `cayleyRoot`. -/
theorem cayleyRoot_def (k : ℕ) : cayleyRoot k = [] := rfl

/-- Depth `|x| = d(x, x⁰)` of a vertex from the root. -/
@[expose] def vertexDepth {k : ℕ} (x : SemiInfiniteCayleyVertex k) : ℕ := x.length

/-- Defining formula for `vertexDepth`. -/
theorem vertexDepth_def {k : ℕ} (x : SemiInfiniteCayleyVertex k) :
    vertexDepth x = x.length := rfl

@[simp, grind =]
theorem vertexDepth_cayleyRoot (k : ℕ) : vertexDepth (cayleyRoot k) = 0 := rfl

@[simp, grind =]
theorem vertexDepth_cons {k : ℕ} (a : Fin k) (x : SemiInfiniteCayleyVertex k) :
    vertexDepth (a :: x) = vertexDepth x + 1 := rfl

@[simp, grind =]
theorem vertexDepth_append_singleton {k : ℕ} (x : SemiInfiniteCayleyVertex k) (a : Fin k) :
    vertexDepth (x ++ [a]) = vertexDepth x + 1 := by
  simp [vertexDepth]

/-- The `n`-th sphere `W_n = {x ∈ V | |x| = n}` of the semi-infinite Cayley tree of order `k`. -/
def sphere (k : ℕ) : ℕ → Finset (SemiInfiniteCayleyVertex k)
  | 0 => {cayleyRoot k}
  | n + 1 => (sphere k n).biUnion fun x ↦ Finset.univ.image fun a : Fin k ↦ a :: x

/-- The `n`-th ball `V_n = ⋃_{m=0}^n W_m = {x ∈ V | |x| ≤ n}` of the semi-infinite Cayley tree. -/
def ball (k : ℕ) : ℕ → Finset (SemiInfiniteCayleyVertex k)
  | 0 => sphere k 0
  | n + 1 => ball k n ∪ sphere k (n + 1)

theorem mem_sphere_iff {k n : ℕ} {x : SemiInfiniteCayleyVertex k} :
    x ∈ sphere k n ↔ vertexDepth x = n := by
  induction n generalizing x with
  | zero =>
    cases x <;> simp [sphere, cayleyRoot, vertexDepth]
  | succ n ih =>
    cases x with
    | nil => simp [sphere, vertexDepth]
    | cons a xs =>
      simp only [sphere, mem_biUnion, mem_image, mem_univ, true_and, List.cons.injEq, vertexDepth,
        List.length_cons, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨y, hy, w, _, rfl⟩
        exact ih.mp hy
      · intro h
        exact ⟨xs, ih.mpr h, a, rfl, rfl⟩

theorem mem_ball_iff {k n : ℕ} {x : SemiInfiniteCayleyVertex k} :
    x ∈ ball k n ↔ vertexDepth x ≤ n := by
  induction n with
  | zero =>
    simp [ball, mem_sphere_iff]
  | succ n ih =>
    simp only [ball, mem_union, ih, mem_sphere_iff]
    omega

theorem sphere_subset_ball (k n : ℕ) : sphere k n ⊆ ball k n := by
  intro x hx
  rw [mem_ball_iff, mem_sphere_iff.mp hx]

theorem ball_mono {k m n : ℕ} (hmn : m ≤ n) : ball k m ⊆ ball k n := by
  intro x hx
  rw [mem_ball_iff] at hx ⊢
  exact hx.trans hmn

theorem disjoint_ball_sphere (k n : ℕ) : Disjoint (ball k n) (sphere k (n + 1)) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_ball_iff] at hx₁
  rw [mem_sphere_iff] at hx₂
  omega

@[simp]
theorem sphere_zero (k : ℕ) : sphere k 0 = {cayleyRoot k} := by rw [sphere]

theorem sphere_succ (k n : ℕ) :
    sphere k (n + 1) = (sphere k n).biUnion fun x ↦ Finset.univ.image fun a : Fin k ↦ a :: x := by
  rw [sphere]

@[simp]
theorem ball_zero (k : ℕ) : ball k 0 = sphere k 0 := by rw [ball]

theorem ball_succ (k n : ℕ) : ball k (n + 1) = ball k n ∪ sphere k (n + 1) := by rw [ball]

@[simp]
theorem root_mem_ball (k n : ℕ) : cayleyRoot k ∈ ball k n :=
  mem_ball_iff.mpr (Nat.zero_le n)

theorem exists_subset_ball {k : ℕ} (Γ : Finset (SemiInfiniteCayleyVertex k)) :
    ∃ n : ℕ, Γ ⊆ ball k n := by
  refine ⟨Γ.sup vertexDepth, fun x hx ↦ mem_ball_iff.mpr (Finset.le_sup (f := vertexDepth) hx)⟩

/-- Direct successors `S(x) = {y ∈ W_{n+1} : d(x, y) = 1}` of a vertex `x` in the semi-infinite
Cayley tree. -/
@[expose] def directSuccessors {k : ℕ} (x : SemiInfiniteCayleyVertex k) :
    Finset (SemiInfiniteCayleyVertex k) :=
  Finset.univ.image fun a : Fin k ↦ a :: x

@[simp, grind =]
theorem mem_directSuccessors_iff {k : ℕ} {x y : SemiInfiniteCayleyVertex k} :
    y ∈ directSuccessors x ↔ ∃ a : Fin k, y = a :: x := by
  simp [directSuccessors, eq_comm]

theorem card_directSuccessors {k : ℕ} (x : SemiInfiniteCayleyVertex k) :
    (directSuccessors x).card = k := by
  rw [directSuccessors, Finset.card_image_of_injective _ (fun a b h ↦ (List.cons.inj h).1),
    Finset.card_univ, Fintype.card_fin]

/-- Nearest-neighbor adjacency `⟨x, y⟩` on the semi-infinite Cayley tree. -/
@[expose] def IsNearestNeighbor (k : ℕ) (x y : SemiInfiniteCayleyVertex k) : Prop :=
  y ∈ directSuccessors x ∨ x ∈ directSuccessors y

theorem isNearestNeighbor_iff {k : ℕ} {x y : SemiInfiniteCayleyVertex k} :
    IsNearestNeighbor k x y ↔ (∃ a : Fin k, y = a :: x) ∨ (∃ a : Fin k, x = a :: y) := by
  simp [IsNearestNeighbor]

theorem isNearestNeighbor_comm {k : ℕ} {x y : SemiInfiniteCayleyVertex k} :
    IsNearestNeighbor k x y ↔ IsNearestNeighbor k y x :=
  or_comm

theorem isNearestNeighbor_irrefl {k : ℕ} (x : SemiInfiniteCayleyVertex k) :
    ¬ IsNearestNeighbor k x x := by
  simp only [IsNearestNeighbor, mem_directSuccessors_iff, not_or, not_exists]
  exact ⟨fun a h ↦ by simpa using congrArg List.length h,
    fun a h ↦ by simpa using congrArg List.length h⟩

instance decidableIsNearestNeighbor (k : ℕ) (x y : SemiInfiniteCayleyVertex k) :
    Decidable (IsNearestNeighbor k x y) :=
  instDecidableOr

/-- Finite set of nearest neighbors of a vertex `x` in the semi-infinite Cayley tree. -/
@[expose] def finsetNeighbors {k : ℕ} (x : SemiInfiniteCayleyVertex k) :
    Finset (SemiInfiniteCayleyVertex k) :=
  match x with
  | [] => directSuccessors []
  | _ :: xs => insert xs (directSuccessors x)

@[simp]
theorem mem_finsetNeighbors_iff {k : ℕ} {x y : SemiInfiniteCayleyVertex k} :
    y ∈ finsetNeighbors x ↔ IsNearestNeighbor k x y := by
  cases x with
  | nil =>
    simp [finsetNeighbors, IsNearestNeighbor]
  | cons a xs =>
    simp only [finsetNeighbors, Finset.mem_insert, mem_directSuccessors_iff, IsNearestNeighbor,
      List.cons.injEq]
    constructor
    · rintro (rfl | ⟨b, rfl⟩)
      · exact Or.inr ⟨a, rfl, rfl⟩
      · exact Or.inl ⟨b, rfl⟩
    · rintro (⟨b, rfl⟩ | ⟨b, hb, rfl⟩)
      · exact Or.inr ⟨b, rfl⟩
      · exact Or.inl rfl

/-- The semi-infinite Cayley tree of order `k` as a `SimpleGraph` with adjacency
`IsNearestNeighbor k`. -/
@[expose] def cayleyGraph (k : ℕ) : SimpleGraph (SemiInfiniteCayleyVertex k) where
  Adj := IsNearestNeighbor k
  symm := ⟨fun _ _ h ↦ isNearestNeighbor_comm.mp h⟩
  loopless := ⟨fun x h ↦ isNearestNeighbor_irrefl x h⟩

@[simp, grind =]
theorem cayleyGraph_adj {k : ℕ} {x y : SemiInfiniteCayleyVertex k} :
    (cayleyGraph k).Adj x y ↔ IsNearestNeighbor k x y :=
  Iff.rfl

instance decidableRelCayleyGraphAdj (k : ℕ) : DecidableRel (cayleyGraph k).Adj :=
  decidableIsNearestNeighbor k

instance fintypeCayleyNeighborSet (k : ℕ) (x : SemiInfiniteCayleyVertex k) :
    Fintype ((cayleyGraph k).neighborSet x) := by
  refine Fintype.ofFinset (finsetNeighbors x) ?_
  intro y
  simp

theorem neighborFinset_cayleyGraph {k : ℕ} (x : SemiInfiniteCayleyVertex k) :
    (cayleyGraph k).neighborFinset x = finsetNeighbors x := by
  ext y
  simp

/-- The root `cayleyRoot k` has degree `k` in `cayleyGraph k`. -/
theorem degree_cayleyGraph_root (k : ℕ) :
    (cayleyGraph k).degree (cayleyRoot k) = k := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_cayleyGraph, cayleyRoot_def,
    finsetNeighbors, card_directSuccessors]

/-- Every non-root vertex `a :: xs` has degree `k + 1` in `cayleyGraph k`. -/
theorem degree_cayleyGraph_cons {k : ℕ} (a : Fin k) (xs : SemiInfiniteCayleyVertex k) :
    (cayleyGraph k).degree (a :: xs) = k + 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_cayleyGraph, finsetNeighbors]
  have hnot : xs ∉ directSuccessors (a :: xs) := by
    rw [mem_directSuccessors_iff]
    rintro ⟨b, hb⟩
    have hlen := congrArg List.length hb
    simp at hlen
    omega
  rw [Finset.card_insert_of_notMem hnot, card_directSuccessors]

private def walkToRoot {k : ℕ} :
    (x : SemiInfiniteCayleyVertex k) → (cayleyGraph k).Walk x []
  | [] => .nil
  | a :: xs =>
    .cons (cayleyGraph_adj.mpr (isNearestNeighbor_iff.mpr (Or.inr ⟨a, rfl⟩))) (walkToRoot xs)

private lemma length_walkToRoot {k : ℕ} (x : SemiInfiniteCayleyVertex k) :
    (walkToRoot x).length = x.length := by
  induction x with
  | nil => rfl
  | cons a xs ih =>
    rw [walkToRoot, SimpleGraph.Walk.length_cons, ih, List.length_cons]

private lemma suffix_of_walk_not_mem_edges_aux {k : ℕ} {u : SemiInfiniteCayleyVertex k}
    {a : Fin k} {x w : SemiInfiniteCayleyVertex k} (r : (cayleyGraph k).Walk x w)
    (hsuf : (a :: u) <:+ x) (hne : s(u, a :: u) ∉ r.edges) : (a :: u) <:+ w := by
  induction r with
  | nil => exact hsuf
  | @cons x y z hxy r ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hne
    have hsuf_y : (a :: u) <:+ y := by
      rw [cayleyGraph_adj, isNearestNeighbor_iff] at hxy
      rcases hxy with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · exact hsuf.trans (List.suffix_cons b x)
      · obtain ⟨t, ht⟩ := hsuf
        cases t with
        | nil =>
          simp only [List.nil_append] at ht
          obtain ⟨rfl, rfl⟩ := List.cons.inj ht
          exact False.elim (hne.1 Sym2.eq_swap)
        | cons c cs =>
          have htail := congrArg List.tail ht
          simp only [List.tail_cons] at htail
          exact ⟨cs, htail⟩
    exact ih hsuf_y hne.2

private lemma suffix_of_walk_not_mem_edges {k : ℕ} {u : SemiInfiniteCayleyVertex k} {a : Fin k}
    {w : SemiInfiniteCayleyVertex k} (q : (cayleyGraph k).Walk (a :: u) w)
    (hne : s(u, a :: u) ∉ q.edges) : (a :: u) <:+ w :=
  suffix_of_walk_not_mem_edges_aux q List.suffix_rfl hne

private lemma closed_trail_eq_nil_aux {k : ℕ} {v : SemiInfiniteCayleyVertex k}
    (p : (cayleyGraph k).Walk v v) (hp : p.IsTrail) : p = .nil := by
  by_contra hne
  cases p with
  | nil => exact hne rfl
  | @cons _ y _ hvy q =>
    have hvy' : IsNearestNeighbor k v y := hvy
    rw [isNearestNeighbor_iff] at hvy'
    rcases hvy' with ⟨a, rfl⟩ | ⟨a, ha⟩
    · have hnot : s(v, a :: v) ∉ q.edges := by
        have hnd := hp.edges_nodup
        simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
        exact hnd.1
      have hsuf := suffix_of_walk_not_mem_edges q hnot
      have hlen := hsuf.length_le
      simp at hlen
    · subst ha
      obtain ⟨z, q', hzv, hcons⟩ := SimpleGraph.Walk.exists_cons_eq_concat hvy q
      have hrev_trail : (SimpleGraph.Walk.cons hvy q).reverse.IsTrail := hp.reverse
      have hrev_eq : (SimpleGraph.Walk.cons hvy q).reverse = .cons hzv.symm q'.reverse := by
        rw [hcons, SimpleGraph.Walk.reverse_concat]
      rw [hrev_eq] at hrev_trail
      have hzv' : IsNearestNeighbor k (a :: y) z := hzv.symm
      rw [isNearestNeighbor_iff] at hzv'
      rcases hzv' with ⟨b, rfl⟩ | ⟨b, hb⟩
      · have hnot : s(a :: y, b :: a :: y) ∉ q'.reverse.edges := by
          have hnd := hrev_trail.edges_nodup
          simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
          exact hnd.1
        have hsuf := suffix_of_walk_not_mem_edges q'.reverse hnot
        have hlen := hsuf.length_le
        simp at hlen
      · have hyz : y = z := (List.cons.inj hb).2
        subst hyz
        have hnd := hp.edges_nodup
        simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
        have hlast : s(a :: y, y) ∈ q.edges := by
          have he := congrArg SimpleGraph.Walk.edges hcons
          rw [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_concat,
            List.concat_eq_append] at he
          cases q' with
          | @cons _ w _ hq'w r' =>
            simp only [SimpleGraph.Walk.edges_cons, List.cons_append, List.cons.injEq] at he
            have hmem : s(y, a :: y) ∈ r'.edges ++ [s(y, a :: y)] := by simp
            rw [← he.2] at hmem
            simpa [Sym2.eq_swap] using hmem
        exact hnd.1 hlast

/-- The semi-infinite Cayley graph `cayleyGraph k` is a tree (`SimpleGraph.IsTree`). -/
theorem isTree_cayleyGraph (k : ℕ) : (cayleyGraph k).IsTree where
  connected := ⟨fun u v ↦ ⟨(walkToRoot u).append (walkToRoot v).reverse⟩⟩
  isAcyclic _ c hc := by
    have heq := closed_trail_eq_nil_aux c hc.isTrail
    exact hc.ne_nil heq

/-- Length of the longest common ancestor suffix of two tree vertices. -/
def commonSuffixLen {k : ℕ} : SemiInfiniteCayleyVertex k → SemiInfiniteCayleyVertex k → ℕ
  | [], _ => 0
  | _, [] => 0
  | a :: xs, b :: ys =>
    if xs.length = ys.length then
      if a = b ∧ xs = ys then xs.length + 1 else commonSuffixLen xs ys
    else if xs.length < ys.length then
      commonSuffixLen (a :: xs) ys
    else
      commonSuffixLen xs (b :: ys)
termination_by xs ys => xs.length + ys.length

theorem commonSuffixLen_le_left {k : ℕ} (x y : SemiInfiniteCayleyVertex k) :
    commonSuffixLen x y ≤ x.length := by
  fun_induction commonSuffixLen x y with
  | case1 => simp
  | case2 => simp
  | case3 => simp
  | case4 _ _ _ _ _ _ ih => exact Nat.le_succ_of_le ih
  | case5 _ _ _ _ _ _ ih => exact ih
  | case6 _ _ _ _ _ _ ih => exact Nat.le_succ_of_le ih

theorem commonSuffixLen_le_right {k : ℕ} (x y : SemiInfiniteCayleyVertex k) :
    commonSuffixLen x y ≤ y.length := by
  fun_induction commonSuffixLen x y with
  | case1 => simp
  | case2 => simp
  | case3 _ _ _ _ hlen => simp [hlen]
  | case4 _ _ _ _ _ _ ih => exact Nat.le_succ_of_le ih
  | case5 _ _ _ _ _ _ ih => exact Nat.le_succ_of_le ih
  | case6 _ _ _ _ _ _ ih => exact ih

/-- Graph distance `d(x, y)` on the semi-infinite Cayley tree. -/
def treeDist {k : ℕ} (x y : SemiInfiniteCayleyVertex k) : ℕ :=
  (x.length - commonSuffixLen x y) + (y.length - commonSuffixLen x y)

@[simp, grind =]
theorem treeDist_self {k : ℕ} (x : SemiInfiniteCayleyVertex k) : treeDist x x = 0 := by
  have h : commonSuffixLen x x = x.length := by
    cases x <;> simp [commonSuffixLen]
  simp [treeDist, h]

@[simp, grind =]
theorem treeDist_root_right {k : ℕ} (x : SemiInfiniteCayleyVertex k) :
    treeDist (cayleyRoot k) x = vertexDepth x := by
  simp [treeDist, cayleyRoot, commonSuffixLen, vertexDepth]

private lemma commonSuffixLen_drop_right {k : ℕ} {x y : SemiInfiniteCayleyVertex k} {b : Fin k}
    (hlt : x.length < (b :: y).length) :
    commonSuffixLen x (b :: y) = commonSuffixLen x y := by
  cases x with
  | nil => simp [commonSuffixLen]
  | cons a xs =>
    have hlt' : xs.length < y.length := by simp at hlt; omega
    have hne : xs.length ≠ y.length := hlt'.ne
    simp [commonSuffixLen, hne, hlt']

private lemma commonSuffixLen_cons_left {k : ℕ} (a : Fin k) (x y : SemiInfiniteCayleyVertex k) :
    commonSuffixLen (a :: x) y =
      if (a :: x) <:+ y then x.length + 1 else commonSuffixLen x y := by
  induction y with
  | nil =>
    cases x <;> simp [commonSuffixLen]
  | cons b ys ih =>
    by_cases hlen : x.length = ys.length
    · by_cases hab : a = b ∧ x = ys
      · rcases hab with ⟨rfl, rfl⟩
        simp [commonSuffixLen]
      · have hsuf : ¬ (a :: x) <:+ (b :: ys) := by
          intro h
          have heq := List.IsSuffix.eq_of_length h (by simp [hlen])
          exact hab ⟨(List.cons.inj heq).1, (List.cons.inj heq).2⟩
        have hlt : x.length < (b :: ys).length := by simp [hlen]
        rw [commonSuffixLen_drop_right hlt]
        simp [commonSuffixLen, hlen, hab, hsuf]
    · by_cases hlt : x.length < ys.length
      · have hsuf_iff : (a :: x) <:+ (b :: ys) ↔ (a :: x) <:+ ys := by
          constructor
          · intro h
            obtain ⟨t, ht⟩ := h
            cases t with
            | nil =>
              simp only [List.nil_append] at ht
              have hlen' := congrArg List.length ht
              simp at hlen'
              omega
            | cons c cs =>
              have htail := congrArg List.tail ht
              simp only [List.tail_cons] at htail
              exact ⟨cs, htail⟩
          · intro h
            exact h.trans (List.suffix_cons b ys)
        have h1 : commonSuffixLen (a :: x) (b :: ys) = commonSuffixLen (a :: x) ys := by
          simp [commonSuffixLen, hlen, hlt]
        have h2 : commonSuffixLen x (b :: ys) = commonSuffixLen x ys :=
          commonSuffixLen_drop_right (by simp; omega)
        rw [h1, h2, ih]
        by_cases hs : (a :: x) <:+ ys
        · have hs' : (a :: x) <:+ (b :: ys) := hsuf_iff.mpr hs
          simp [hs, hs']
        · have hs' : ¬ (a :: x) <:+ (b :: ys) := fun h ↦ hs (hsuf_iff.mp h)
          simp [hs, hs']
      · have hsuf : ¬ (a :: x) <:+ (b :: ys) := by
          intro h
          have hl := h.length_le
          simp at hl
          omega
        have h1 : commonSuffixLen (a :: x) (b :: ys) = commonSuffixLen x (b :: ys) := by
          simp [commonSuffixLen, hlen, hlt]
        rw [h1]
        simp [hsuf]

private lemma commonSuffixLen_eq_length_of_suffix {k : ℕ} {x y : SemiInfiniteCayleyVertex k}
    (hsuf : x <:+ y) : commonSuffixLen x y = x.length := by
  induction x generalizing y with
  | nil => simp [commonSuffixLen]
  | cons a xs _ =>
    obtain ⟨p, hp⟩ := hsuf
    subst hp
    induction p with
    | nil => simp [commonSuffixLen]
    | cons c cs ihp =>
      rw [List.cons_append, commonSuffixLen_drop_right]
      · exact ihp
      · simp

private lemma treeDist_le_add_one_of_cons {k : ℕ} (a : Fin k) (x z : SemiInfiniteCayleyVertex k) :
    treeDist x z ≤ treeDist (a :: x) z + 1 ∧ treeDist (a :: x) z ≤ treeDist x z + 1 := by
  rw [treeDist, treeDist, commonSuffixLen_cons_left]
  split_ifs with hsuf
  · have hsuf_x : x <:+ z := (List.suffix_cons a x).trans hsuf
    have hc_x : commonSuffixLen x z = x.length := commonSuffixLen_eq_length_of_suffix hsuf_x
    have hlen : (a :: x).length ≤ z.length := hsuf.length_le
    simp only [List.length_cons] at hlen ⊢
    rw [hc_x]
    omega
  · have hle := commonSuffixLen_le_left x z
    simp only [List.length_cons]
    omega

private lemma exists_walk_length_eq_treeDist {k : ℕ} (x y : SemiInfiniteCayleyVertex k) :
    ∃ p : (cayleyGraph k).Walk x y, p.length = treeDist x y := by
  fun_induction commonSuffixLen x y with
  | case1 y =>
    refine ⟨(walkToRoot y).reverse, ?_⟩
    rw [SimpleGraph.Walk.length_reverse, length_walkToRoot]
    simp [treeDist, commonSuffixLen]
  | case2 x =>
    refine ⟨walkToRoot x, ?_⟩
    rw [length_walkToRoot]
    cases x <;> simp [treeDist, commonSuffixLen]
  | case3 a xs b ys hlen h =>
    rcases h with ⟨rfl, rfl⟩
    refine ⟨.nil, ?_⟩
    simp [treeDist, commonSuffixLen]
  | case4 a xs b ys hlen h ih =>
    obtain ⟨p, hp⟩ := ih
    have h1 : (cayleyGraph k).Adj (a :: xs) xs :=
      isNearestNeighbor_iff.mpr (Or.inr ⟨a, rfl⟩)
    have h2 : (cayleyGraph k).Adj ys (b :: ys) :=
      isNearestNeighbor_iff.mpr (Or.inl ⟨b, rfl⟩)
    refine ⟨SimpleGraph.Walk.cons h1 (p.concat h2), ?_⟩
    have hl1 := commonSuffixLen_le_left xs ys
    have hl2 := commonSuffixLen_le_right xs ys
    rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_concat, hp,
      treeDist, treeDist, commonSuffixLen]
    simp only [hlen, h, ↓reduceIte, List.length_cons]
    omega
  | case5 a xs b ys hlen hlt ih =>
    obtain ⟨p, hp⟩ := ih
    have h2 : (cayleyGraph k).Adj ys (b :: ys) :=
      isNearestNeighbor_iff.mpr (Or.inl ⟨b, rfl⟩)
    refine ⟨p.concat h2, ?_⟩
    have hl := commonSuffixLen_le_right (a :: xs) ys
    rw [SimpleGraph.Walk.length_concat, hp, treeDist, treeDist, commonSuffixLen]
    simp only [hlen, hlt, ↓reduceIte, List.length_cons]
    omega
  | case6 a xs b ys hlen hlt ih =>
    obtain ⟨p, hp⟩ := ih
    have h1 : (cayleyGraph k).Adj (a :: xs) xs :=
      isNearestNeighbor_iff.mpr (Or.inr ⟨a, rfl⟩)
    refine ⟨SimpleGraph.Walk.cons h1 p, ?_⟩
    have hl := commonSuffixLen_le_left xs (b :: ys)
    rw [SimpleGraph.Walk.length_cons, hp, treeDist, treeDist, commonSuffixLen]
    have hgt : ¬ xs.length < ys.length := by omega
    simp only [hlen, hgt, ↓reduceIte, List.length_cons]
    omega

private lemma treeDist_le_walk_length {k : ℕ} {x y : SemiInfiniteCayleyVertex k}
    (p : (cayleyGraph k).Walk x y) : treeDist x y ≤ p.length := by
  induction p with
  | nil => simp
  | @cons u v w huv q ih =>
    rw [cayleyGraph_adj, isNearestNeighbor_iff] at huv
    rcases huv with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · have h1 := (treeDist_le_add_one_of_cons a u w).1
      simp only [SimpleGraph.Walk.length_cons]
      omega
    · have h2 := (treeDist_le_add_one_of_cons a v w).2
      simp only [SimpleGraph.Walk.length_cons]
      omega

/-- Exact coincidence of `treeDist` with the `SimpleGraph` metric `(cayleyGraph k).dist`. -/
theorem dist_cayleyGraph_eq_treeDist {k : ℕ} (x y : SemiInfiniteCayleyVertex k) :
    (cayleyGraph k).dist x y = treeDist x y := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := exists_walk_length_eq_treeDist x y
    exact (SimpleGraph.dist_le p).trans_eq hp
  · obtain ⟨p, hp⟩ := (isTree_cayleyGraph k).connected.exists_walk_length_eq_dist x y
    exact (treeDist_le_walk_length p).trans_eq hp

/-- Second nearest-neighbor relation `d(x, y) = 2`. -/
@[expose] def IsSecondNeighbor (k : ℕ) (x y : SemiInfiniteCayleyVertex k) : Prop :=
  treeDist x y = 2

/-- Prolonged second nearest-neighbor relation `>\widetilde{x, y}<` (`d(x, y) = 2` and
`|x| ≠ |y|`). -/
@[expose] def IsProlongedSecondNeighbor (k : ℕ) (x y : SemiInfiniteCayleyVertex k) : Prop :=
  IsSecondNeighbor k x y ∧ vertexDepth x ≠ vertexDepth y

/-- One-level next-nearest-neighbor relation `>\overline{x, y}<` (`d(x, y) = 2` and
`|x| = |y|`). -/
@[expose] def IsOneLevelSecondNeighbor (k : ℕ) (x y : SemiInfiniteCayleyVertex k) : Prop :=
  IsSecondNeighbor k x y ∧ vertexDepth x = vertexDepth y

theorem isOneLevelSecondNeighbor_iff_siblings {k : ℕ} {x y : SemiInfiniteCayleyVertex k} :
    IsOneLevelSecondNeighbor k x y ↔
      ∃ (z : SemiInfiniteCayleyVertex k) (a b : Fin k), a ≠ b ∧ x = a :: z ∧ y = b :: z := by
  constructor
  · rintro ⟨hd, hlen⟩
    cases x with
    | nil =>
      cases y <;> simp [IsSecondNeighbor, treeDist, commonSuffixLen, vertexDepth] at hd hlen
    | cons a xs =>
      cases y with
      | nil => simp [vertexDepth] at hlen
      | cons b ys =>
        have hxs : xs.length = ys.length := by simpa [vertexDepth] using hlen
        by_cases hab : a = b ∧ xs = ys
        · rcases hab with ⟨rfl, rfl⟩
          simp [IsSecondNeighbor] at hd
        · have hc : commonSuffixLen (a :: xs) (b :: ys) = commonSuffixLen xs ys := by
            simp [commonSuffixLen, hxs, hab]
          have hle : commonSuffixLen xs ys ≤ xs.length := commonSuffixLen_le_left xs ys
          have hdiff : xs.length + 1 - commonSuffixLen xs ys = 1 := by
            simp only [IsSecondNeighbor, treeDist, List.length_cons, hc, hxs] at hd
            omega
          have hcs : commonSuffixLen xs ys = xs.length := by omega
          have hxy : xs = ys := by
            cases xs with
            | nil =>
              cases ys with
              | nil => rfl
              | cons _ _ => simp at hxs
            | cons c xs' =>
              cases ys with
              | nil => simp at hxs
              | cons d ys' =>
                have hxs' : xs'.length = ys'.length := by simpa using hxs
                by_cases hcd : c = d ∧ xs' = ys'
                · rcases hcd with ⟨rfl, rfl⟩
                  rfl
                · have hc' : commonSuffixLen (c :: xs') (d :: ys') = commonSuffixLen xs' ys' := by
                    simp [commonSuffixLen, hxs', hcd]
                  have hle' := commonSuffixLen_le_left xs' ys'
                  rw [hc', List.length_cons] at hcs
                  omega
          subst hxy
          have hne : a ≠ b := fun h ↦ hab ⟨h, rfl⟩
          exact ⟨xs, a, b, hne, rfl, rfl⟩
  · rintro ⟨z, a, b, hne, rfl, rfl⟩
    have hc : commonSuffixLen (a :: z) (b :: z) = z.length := by
      cases z <;> simp [commonSuffixLen, hne]
    simp [IsOneLevelSecondNeighbor, IsSecondNeighbor, treeDist, hc, vertexDepth]

theorem isOneLevelSecondNeighbor_comm {k : ℕ} {x y : SemiInfiniteCayleyVertex k} :
    IsOneLevelSecondNeighbor k x y ↔ IsOneLevelSecondNeighbor k y x := by
  simp only [isOneLevelSecondNeighbor_iff_siblings]
  constructor
  · rintro ⟨z, a, b, hne, rfl, rfl⟩
    exact ⟨z, b, a, hne.symm, rfl, rfl⟩
  · rintro ⟨z, a, b, hne, rfl, rfl⟩
    exact ⟨z, b, a, hne.symm, rfl, rfl⟩

theorem isOneLevelSecondNeighbor_irrefl {k : ℕ} (x : SemiInfiniteCayleyVertex k) :
    ¬ IsOneLevelSecondNeighbor k x x := by
  intro h
  simp [IsOneLevelSecondNeighbor, IsSecondNeighbor] at h

instance decidableIsSecondNeighbor (k : ℕ) (x y : SemiInfiniteCayleyVertex k) :
    Decidable (IsSecondNeighbor k x y) :=
  Nat.decEq _ _

instance decidableIsOneLevelSecondNeighbor (k : ℕ) (x y : SemiInfiniteCayleyVertex k) :
    Decidable (IsOneLevelSecondNeighbor k x y) :=
  instDecidableAnd

/-- Finite set of one-level second nearest-neighbors of a vertex `x`. -/
@[expose] def finsetOneLevelNeighbors (k : ℕ) (x : SemiInfiniteCayleyVertex k) :
    Finset (SemiInfiniteCayleyVertex k) :=
  match x with
  | [] => ∅
  | a :: xs => (Finset.univ.filter (fun b : Fin k ↦ b ≠ a)).image fun b : Fin k ↦ b :: xs

@[simp]
theorem mem_finsetOneLevelNeighbors_iff {k : ℕ} {x y : SemiInfiniteCayleyVertex k} :
    y ∈ finsetOneLevelNeighbors k x ↔ IsOneLevelSecondNeighbor k x y := by
  rw [isOneLevelSecondNeighbor_iff_siblings]
  cases x with
  | nil =>
    simp [finsetOneLevelNeighbors]
  | cons a xs =>
    simp only [finsetOneLevelNeighbors, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, List.cons.injEq]
    constructor
    · rintro ⟨b, hba, rfl⟩
      exact ⟨xs, a, b, hba.symm, ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨z, c, b, hcb, ⟨rfl, rfl⟩, rfl⟩
      exact ⟨b, hcb.symm, rfl⟩

theorem isSecondNeighbor_iff_dist {k : ℕ} {x y : SemiInfiniteCayleyVertex k} :
    IsSecondNeighbor k x y ↔ (cayleyGraph k).dist x y = 2 := by
  rw [IsSecondNeighbor, dist_cayleyGraph_eq_treeDist]

theorem isOneLevelSecondNeighbor_mem_ball {k n : ℕ} {x y : SemiInfiniteCayleyVertex k}
    (hx : x ∈ ball k n) (hxy : IsOneLevelSecondNeighbor k x y) : y ∈ ball k n := by
  rw [mem_ball_iff] at hx ⊢
  exact hxy.2.symm.trans_le hx

theorem isNearestNeighbor_mem_ball_succ {k n : ℕ} {x y : SemiInfiniteCayleyVertex k}
    (hx : x ∈ ball k n) (hxy : IsNearestNeighbor k x y) : y ∈ ball k (n + 1) := by
  rw [mem_ball_iff] at hx ⊢
  rw [isNearestNeighbor_iff] at hxy
  rcases hxy with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · simp only [vertexDepth_cons]
    omega
  · simp only [vertexDepth_cons] at hx
    omega

theorem mem_finsetNeighbors_notMem_ball_iff {k n : ℕ} {x y : SemiInfiniteCayleyVertex k}
    (hx : x ∈ ball k n) :
    (y ∈ finsetNeighbors x ∧ y ∉ ball k n) ↔ x ∈ sphere k n ∧ y ∈ directSuccessors x := by
  rw [mem_ball_iff] at hx
  rw [mem_finsetNeighbors_iff, isNearestNeighbor_iff, mem_ball_iff, mem_sphere_iff,
    mem_directSuccessors_iff]
  constructor
  · rintro ⟨⟨a, rfl⟩ | ⟨a, rfl⟩, hyn⟩
    · simp only [vertexDepth_cons] at hyn ⊢
      exact ⟨by omega, a, rfl⟩
    · simp only [vertexDepth_cons] at hx
      omega
  · rintro ⟨hxn, a, rfl⟩
    simp only [vertexDepth_cons]
    exact ⟨Or.inl ⟨a, rfl⟩, by omega⟩

/-- The three-state SOS spin space `Φ = {0, 1, 2}`. -/
abbrev SOSState := Fin 3

/-- Absolute spin difference `|σ(x) - σ(y)|` in `ℝ`. -/
@[expose] def spinDiff (i j : SOSState) : ℝ := |(i : ℝ) - (j : ℝ)|

theorem spinDiff_def (i j : SOSState) : spinDiff i j = |(i : ℝ) - (j : ℝ)| := rfl

theorem spinDiff_nonneg (i j : SOSState) : 0 ≤ spinDiff i j := abs_nonneg _

@[simp, grind =]
theorem spinDiff_self (i : SOSState) : spinDiff i i = 0 := by
  simp [spinDiff]

theorem spinDiff_comm (i j : SOSState) : spinDiff i j = spinDiff j i := by
  simpa [spinDiff] using abs_sub_comm (i : ℝ) (j : ℝ)

@[simp] theorem spinDiff_zero_one : spinDiff 0 1 = 1 := by norm_num [spinDiff]
@[simp] theorem spinDiff_zero_two : spinDiff 0 2 = 2 := by norm_num [spinDiff]
@[simp] theorem spinDiff_one_zero : spinDiff 1 0 = 1 := by norm_num [spinDiff]
@[simp] theorem spinDiff_one_two : spinDiff 1 2 = 1 := by norm_num [spinDiff]
@[simp] theorem spinDiff_two_zero : spinDiff 2 0 = 2 := by norm_num [spinDiff]
@[simp] theorem spinDiff_two_one : spinDiff 2 1 = 1 := by norm_num [spinDiff]

end

end TreeGeometry

end Papers.arxiv_2307_02235
