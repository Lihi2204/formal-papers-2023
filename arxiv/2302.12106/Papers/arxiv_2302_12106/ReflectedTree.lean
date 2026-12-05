module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Blanco, Linda Cook, Meike Hatzel,
   Claire Hilaire, Freddie Illingworth, Rose McCarty, "On tree decompositions whose trees are
   minors", arXiv:2302.12106, https://arxiv.org/abs/2302.12106, DOI:
   https://doi.org/10.1002/jgt.23083. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Combinatorics.GraphMinor.TreeAttachment

/-!
# The Reflected-Tree Family $G_r$ and Its Treewidth

This module formalizes Section 4's recursive reflected-tree family `G_r`, its connectedness,
non-acyclicity, and exact treewidth `2` from
`arXiv_20230223.tex`:

1. **Reflected-tree family (`ReflectedTreeVertex`, `reflectedTree`)**: recursive construction of
   `G_r` with singleton base `G_1`, two distinct root vertices `reflectedTreeRoot₁ r` and
   `reflectedTreeRoot₂ r` for `r ≥ 2`, disjoint left and right copies `reflectedTreeLeft` and
   `reflectedTreeRight` of `G_{r-1}`, reflection automorphism `reflectedTreeSwap`, and the `4`-cycle
   isomorphism `reflectedTreeTwoIsoCycleGraphFour : reflectedTree 2 ≃g cycleGraph 4`.
2. **Connectivity, non-acyclicity, and exact treewidth `2`**: connectedness of `G_r` for `r ≥ 1`
   (`connected_reflectedTree`), existence of a cycle for `r ≥ 2` (`not_isAcyclic_reflectedTree`),
   existence of a width-`2` tree decomposition whose root bag contains both root vertices
   (`exists_rooted_isTreeDecompositionOfWidthLe_reflectedTree`), and
   `(reflectedTree r).treewidth = 2` for `r ≥ 2` (`treewidth_reflectedTree`).

## Main declarations

* `Papers.arxiv_2302_12106.ReflectedTreeVertex`,
  `Papers.arxiv_2302_12106.reflectedTreeRoot₁`,
  `Papers.arxiv_2302_12106.reflectedTreeRoot₂`,
  `Papers.arxiv_2302_12106.reflectedTreeLeft`,
  `Papers.arxiv_2302_12106.reflectedTreeRight`,
  `Papers.arxiv_2302_12106.reflectedTree`,
  `Papers.arxiv_2302_12106.reflectedTreeLeftEmb`,
  `Papers.arxiv_2302_12106.reflectedTreeRightEmb`,
  `Papers.arxiv_2302_12106.reflectedTreeSwap`,
  `Papers.arxiv_2302_12106.reflectedTreeTwoIsoCycleGraphFour`
* `Papers.arxiv_2302_12106.connected_reflectedTree`,
  `Papers.arxiv_2302_12106.not_isAcyclic_reflectedTree`,
  `Papers.arxiv_2302_12106.exists_rooted_isTreeDecompositionOfWidthLe_reflectedTree`,
  `Papers.arxiv_2302_12106.treewidth_reflectedTree`

## Source correspondence

Corresponds to `arXiv_20230223.tex`:

* `\label{sec:construction}` (Definition 4.1) — `ReflectedTreeVertex`, `reflectedTreeRoot₁`,
  `reflectedTreeRoot₂`, `reflectedTreeLeft`, `reflectedTreeRight`, `reflectedTree`,
  `reflectedTreeLeftEmb`, `reflectedTreeRightEmb`, `reflectedTreeSwap`,
  `reflectedTreeTwoIsoCycleGraphFour`, `connected_reflectedTree`, `not_isAcyclic_reflectedTree`,
  `exists_rooted_isTreeDecompositionOfWidthLe_reflectedTree`, `treewidth_reflectedTree`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_12106

open SimpleGraph

/-! ### 1. Definition of the Reflected-Tree Family $G_r$ -/

section ReflectedTreeDef

/-- Vertex type of the `r`-th reflected-tree `G_r`: a singleton for `r ≤ 1`, and for `r = m + 2`
two new root vertices (`Bool`) together with two disjoint copies of
`ReflectedTreeVertex (m + 1)`. -/
def ReflectedTreeVertex : ℕ → Type
  | 0 => PUnit
  | 1 => PUnit
  | m + 2 => Bool ⊕ (ReflectedTreeVertex (m + 1) ⊕ ReflectedTreeVertex (m + 1))

/-- Finite type instance on `ReflectedTreeVertex r`. -/
instance instFintypeReflectedTreeVertex : (r : ℕ) → Fintype (ReflectedTreeVertex r)
  | 0 => inferInstanceAs (Fintype PUnit)
  | 1 => inferInstanceAs (Fintype PUnit)
  | m + 2 =>
    have := instFintypeReflectedTreeVertex (m + 1)
    inferInstanceAs (Fintype (Bool ⊕ (ReflectedTreeVertex (m + 1) ⊕ ReflectedTreeVertex (m + 1))))

/-- Decidable equality instance on `ReflectedTreeVertex r`. -/
instance instDecidableEqReflectedTreeVertex : (r : ℕ) → DecidableEq (ReflectedTreeVertex r)
  | 0 => inferInstanceAs (DecidableEq PUnit)
  | 1 => inferInstanceAs (DecidableEq PUnit)
  | m + 2 =>
    have := instDecidableEqReflectedTreeVertex (m + 1)
    inferInstanceAs
      (DecidableEq (Bool ⊕ (ReflectedTreeVertex (m + 1) ⊕ ReflectedTreeVertex (m + 1))))

/-- Inhabited instance on `ReflectedTreeVertex r`. -/
instance instInhabitedReflectedTreeVertex (r : ℕ) : Inhabited (ReflectedTreeVertex r) :=
  ⟨match r with
  | 0 => PUnit.unit
  | 1 => PUnit.unit
  | _ + 2 => Sum.inl false⟩

/-- First root vertex `u` of the `r`-th reflected-tree `G_r` (coinciding with `reflectedTreeRoot₂`
when `r ≤ 1`). -/
def reflectedTreeRoot₁ : (r : ℕ) → ReflectedTreeVertex r
  | 0 => PUnit.unit
  | 1 => PUnit.unit
  | _ + 2 => Sum.inl false

/-- Second root vertex `v` of the `r`-th reflected-tree `G_r` (coinciding with `reflectedTreeRoot₁`
when `r ≤ 1`). -/
def reflectedTreeRoot₂ : (r : ℕ) → ReflectedTreeVertex r
  | 0 => PUnit.unit
  | 1 => PUnit.unit
  | _ + 2 => Sum.inl true

/-- Inclusion of the first copy `H` of `G_{m+1}` into `G_{m+2}`. -/
def reflectedTreeLeft {m : ℕ} (x : ReflectedTreeVertex (m + 1)) :
    ReflectedTreeVertex (m + 2) :=
  Sum.inr (Sum.inl x)

/-- Inclusion of the second copy `H'` of `G_{m+1}` into `G_{m+2}`. -/
def reflectedTreeRight {m : ℕ} (x : ReflectedTreeVertex (m + 1)) :
    ReflectedTreeVertex (m + 2) :=
  Sum.inr (Sum.inr x)

@[simp]
theorem reflectedTreeRoot₁_ne_root₂_succ (m : ℕ) :
    reflectedTreeRoot₁ (m + 2) ≠ reflectedTreeRoot₂ (m + 2) := by
  rintro ⟨⟩

/-- For `r ≥ 2`, the two root vertices `reflectedTreeRoot₁ r` and `reflectedTreeRoot₂ r` are
distinct. -/
theorem reflectedTreeRoot₁_ne_root₂ {r : ℕ} (hr : 2 ≤ r) :
    reflectedTreeRoot₁ r ≠ reflectedTreeRoot₂ r := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
  exact reflectedTreeRoot₁_ne_root₂_succ m

@[simp]
theorem reflectedTreeRoot₁_ne_left {m : ℕ} (x : ReflectedTreeVertex (m + 1)) :
    reflectedTreeRoot₁ (m + 2) ≠ reflectedTreeLeft x := by
  rintro ⟨⟩

@[simp]
theorem reflectedTreeRoot₁_ne_right {m : ℕ} (x : ReflectedTreeVertex (m + 1)) :
    reflectedTreeRoot₁ (m + 2) ≠ reflectedTreeRight x := by
  rintro ⟨⟩

@[simp]
theorem reflectedTreeRoot₂_ne_left {m : ℕ} (x : ReflectedTreeVertex (m + 1)) :
    reflectedTreeRoot₂ (m + 2) ≠ reflectedTreeLeft x := by
  rintro ⟨⟩

@[simp]
theorem reflectedTreeRoot₂_ne_right {m : ℕ} (x : ReflectedTreeVertex (m + 1)) :
    reflectedTreeRoot₂ (m + 2) ≠ reflectedTreeRight x := by
  rintro ⟨⟩

@[simp]
theorem reflectedTreeLeft_ne_right {m : ℕ} (x y : ReflectedTreeVertex (m + 1)) :
    reflectedTreeLeft x ≠ reflectedTreeRight y := by
  rintro ⟨⟩

@[simp]
theorem reflectedTreeLeft_inj {m : ℕ} {x y : ReflectedTreeVertex (m + 1)} :
    reflectedTreeLeft x = reflectedTreeLeft y ↔ x = y :=
  ⟨fun h ↦ by cases h; rfl, congrArg _⟩

@[simp]
theorem reflectedTreeRight_inj {m : ℕ} {x y : ReflectedTreeVertex (m + 1)} :
    reflectedTreeRight x = reflectedTreeRight y ↔ x = y :=
  ⟨fun h ↦ by cases h; rfl, congrArg _⟩

/-- Exhaustive case decomposition of vertices in `ReflectedTreeVertex (m + 2)`. -/
theorem eq_root_or_left_or_right {m : ℕ} (a : ReflectedTreeVertex (m + 2)) :
    a = reflectedTreeRoot₁ (m + 2) ∨ a = reflectedTreeRoot₂ (m + 2) ∨
      (∃ x, a = reflectedTreeLeft x) ∨ (∃ x, a = reflectedTreeRight x) := by
  rcases a with (_ | _) | (x | x)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl ⟨x, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨x, rfl⟩))

/-- The `r`-th reflected-tree `G_r`: edgeless singleton for `r ≤ 1`, and for `r = m + 2` formed
from two disjoint copies of `G_{m+1}` plus two new root vertices adjacent to the respective roots
of both copies. -/
def reflectedTree : (r : ℕ) → SimpleGraph (ReflectedTreeVertex r)
  | 0 => ⊥
  | 1 => ⊥
  | m + 2 =>
    { Adj := fun a b ↦
        match a, b with
        | .inl false, .inr (.inl x) => x = reflectedTreeRoot₁ (m + 1)
        | .inl false, .inr (.inr x) => x = reflectedTreeRoot₁ (m + 1)
        | .inl true, .inr (.inl x) => x = reflectedTreeRoot₂ (m + 1)
        | .inl true, .inr (.inr x) => x = reflectedTreeRoot₂ (m + 1)
        | .inr (.inl x), .inl false => x = reflectedTreeRoot₁ (m + 1)
        | .inr (.inr x), .inl false => x = reflectedTreeRoot₁ (m + 1)
        | .inr (.inl x), .inl true => x = reflectedTreeRoot₂ (m + 1)
        | .inr (.inr x), .inl true => x = reflectedTreeRoot₂ (m + 1)
        | .inr (.inl x), .inr (.inl y) => (reflectedTree (m + 1)).Adj x y
        | .inr (.inr x), .inr (.inr y) => (reflectedTree (m + 1)).Adj x y
        | _, _ => False
      symm := ⟨fun a b h ↦ by
        rcases a with (_ | _) | (x | x) <;> rcases b with (_ | _) | (y | y) <;>
          dsimp only at h ⊢ <;> first | exact h | exact h.symm⟩
      loopless := ⟨fun a h ↦ by
        rcases a with (_ | _) | (x | x) <;>
          dsimp only at h <;> exact (reflectedTree (m + 1)).loopless.irrefl _ h⟩ }

/-- Decidable adjacency instance for `reflectedTree r`. -/
instance instDecidableRelReflectedTreeAdj : (r : ℕ) → DecidableRel (reflectedTree r).Adj
  | 0 => inferInstanceAs (DecidableRel (⊥ : SimpleGraph PUnit).Adj)
  | 1 => inferInstanceAs (DecidableRel (⊥ : SimpleGraph PUnit).Adj)
  | m + 2 => by
    have := instDecidableRelReflectedTreeAdj (m + 1)
    intro a b
    dsimp only [reflectedTree]
    rcases a with (_ | _) | (x | x) <;> rcases b with (_ | _) | (y | y) <;>
      exact inferInstance

@[simp]
theorem reflectedTree_adj_root₁_left {m : ℕ} (x : ReflectedTreeVertex (m + 1)) :
    (reflectedTree (m + 2)).Adj (reflectedTreeRoot₁ (m + 2)) (reflectedTreeLeft x) ↔
      x = reflectedTreeRoot₁ (m + 1) := Iff.rfl

@[simp]
theorem reflectedTree_adj_left_root₁ {m : ℕ} (x : ReflectedTreeVertex (m + 1)) :
    (reflectedTree (m + 2)).Adj (reflectedTreeLeft x) (reflectedTreeRoot₁ (m + 2)) ↔
      x = reflectedTreeRoot₁ (m + 1) := Iff.rfl

@[simp]
theorem reflectedTree_adj_root₁_right {m : ℕ} (x : ReflectedTreeVertex (m + 1)) :
    (reflectedTree (m + 2)).Adj (reflectedTreeRoot₁ (m + 2)) (reflectedTreeRight x) ↔
      x = reflectedTreeRoot₁ (m + 1) := Iff.rfl

@[simp]
theorem reflectedTree_adj_right_root₁ {m : ℕ} (x : ReflectedTreeVertex (m + 1)) :
    (reflectedTree (m + 2)).Adj (reflectedTreeRight x) (reflectedTreeRoot₁ (m + 2)) ↔
      x = reflectedTreeRoot₁ (m + 1) := Iff.rfl

@[simp]
theorem reflectedTree_adj_root₂_left {m : ℕ} (x : ReflectedTreeVertex (m + 1)) :
    (reflectedTree (m + 2)).Adj (reflectedTreeRoot₂ (m + 2)) (reflectedTreeLeft x) ↔
      x = reflectedTreeRoot₂ (m + 1) := Iff.rfl

@[simp]
theorem reflectedTree_adj_left_root₂ {m : ℕ} (x : ReflectedTreeVertex (m + 1)) :
    (reflectedTree (m + 2)).Adj (reflectedTreeLeft x) (reflectedTreeRoot₂ (m + 2)) ↔
      x = reflectedTreeRoot₂ (m + 1) := Iff.rfl

@[simp]
theorem reflectedTree_adj_root₂_right {m : ℕ} (x : ReflectedTreeVertex (m + 1)) :
    (reflectedTree (m + 2)).Adj (reflectedTreeRoot₂ (m + 2)) (reflectedTreeRight x) ↔
      x = reflectedTreeRoot₂ (m + 1) := Iff.rfl

@[simp]
theorem reflectedTree_adj_right_root₂ {m : ℕ} (x : ReflectedTreeVertex (m + 1)) :
    (reflectedTree (m + 2)).Adj (reflectedTreeRight x) (reflectedTreeRoot₂ (m + 2)) ↔
      x = reflectedTreeRoot₂ (m + 1) := Iff.rfl

@[simp]
theorem reflectedTree_adj_left_left {m : ℕ} (x y : ReflectedTreeVertex (m + 1)) :
    (reflectedTree (m + 2)).Adj (reflectedTreeLeft x) (reflectedTreeLeft y) ↔
      (reflectedTree (m + 1)).Adj x y := Iff.rfl

@[simp]
theorem reflectedTree_adj_right_right {m : ℕ} (x y : ReflectedTreeVertex (m + 1)) :
    (reflectedTree (m + 2)).Adj (reflectedTreeRight x) (reflectedTreeRight y) ↔
      (reflectedTree (m + 1)).Adj x y := Iff.rfl

@[simp]
theorem not_reflectedTree_adj_root₁_root₂ (m : ℕ) :
    ¬ (reflectedTree (m + 2)).Adj (reflectedTreeRoot₁ (m + 2)) (reflectedTreeRoot₂ (m + 2)) :=
  not_false

@[simp]
theorem not_reflectedTree_adj_root₂_root₁ (m : ℕ) :
    ¬ (reflectedTree (m + 2)).Adj (reflectedTreeRoot₂ (m + 2)) (reflectedTreeRoot₁ (m + 2)) :=
  not_false

@[simp]
theorem not_reflectedTree_adj_left_right {m : ℕ} (x y : ReflectedTreeVertex (m + 1)) :
    ¬ (reflectedTree (m + 2)).Adj (reflectedTreeLeft x) (reflectedTreeRight y) :=
  not_false

@[simp]
theorem not_reflectedTree_adj_right_left {m : ℕ} (x y : ReflectedTreeVertex (m + 1)) :
    ¬ (reflectedTree (m + 2)).Adj (reflectedTreeRight x) (reflectedTreeLeft y) :=
  not_false

/-- Induced-subgraph embedding of the first copy `H` of `G_{m+1}` into `G_{m+2}`. -/
def reflectedTreeLeftEmb (m : ℕ) : reflectedTree (m + 1) ↪g reflectedTree (m + 2) where
  toFun := reflectedTreeLeft
  inj' := fun _ _ h ↦ reflectedTreeLeft_inj.mp h
  map_rel_iff' := Iff.rfl

/-- Induced-subgraph embedding of the second copy `H'` of `G_{m+1}` into `G_{m+2}`. -/
def reflectedTreeRightEmb (m : ℕ) : reflectedTree (m + 1) ↪g reflectedTree (m + 2) where
  toFun := reflectedTreeRight
  inj' := fun _ _ h ↦ reflectedTreeRight_inj.mp h
  map_rel_iff' := Iff.rfl

/-- Reflection automorphism of `G_{m+2}` swapping the two copies `H` and `H'` and fixing both
root vertices. -/
def reflectedTreeSwap (m : ℕ) : reflectedTree (m + 2) ≃g reflectedTree (m + 2) where
  toFun
    | .inl b => .inl b
    | .inr (.inl x) => .inr (.inr x)
    | .inr (.inr x) => .inr (.inl x)
  invFun
    | .inl b => .inl b
    | .inr (.inl x) => .inr (.inr x)
    | .inr (.inr x) => .inr (.inl x)
  left_inv a := by rcases a with _ | (_ | _) <;> rfl
  right_inv a := by rcases a with _ | (_ | _) <;> rfl
  map_rel_iff' := by
    intro a b
    rcases a with (_ | _) | (x | x) <;> rcases b with (_ | _) | (y | y) <;> rfl

/-- Graph isomorphism identifying `G_2` with the `4`-cycle `cycleGraph 4`. -/
def reflectedTreeTwoIsoCycleGraphFour : reflectedTree 2 ≃g cycleGraph 4 where
  toFun
    | .inl false => 0
    | .inr (.inl _) => 1
    | .inl true => 2
    | .inr (.inr _) => 3
  invFun
    | 0 => .inl false
    | 1 => .inr (.inl PUnit.unit)
    | 2 => .inl true
    | 3 => .inr (.inr PUnit.unit)
  left_inv a := by rcases a with (_ | _) | (_ | _) <;> rfl
  right_inv i := by fin_cases i <;> rfl
  map_rel_iff' := by
    decide

end ReflectedTreeDef

/-! ### 2. Connectivity, Non-Acyclicity, and Treewidth `2` -/

section ReflectedTreeWidth

/-- For every `r ≥ 1`, the `r`-th reflected-tree `G_r` is connected. -/
theorem connected_reflectedTree {r : ℕ} (hr : 1 ≤ r) : (reflectedTree r).Connected := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  induction m with
  | zero =>
    refine (connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨reflectedTreeRoot₁ 1⟩⟩
    cases a; cases b; exact Reachable.rfl
  | succ m ih =>
    refine (connected_iff _).mpr ⟨?_, ⟨reflectedTreeRoot₁ (m + 2)⟩⟩
    have to_root₁ : ∀ a : ReflectedTreeVertex (m + 2),
        (reflectedTree (m + 2)).Reachable (reflectedTreeRoot₁ (m + 2)) a := by
      have hl₁ : (reflectedTree (m + 2)).Reachable (reflectedTreeRoot₁ (m + 2))
          (reflectedTreeLeft (reflectedTreeRoot₁ (m + 1))) :=
        Adj.reachable (by simp)
      have hr₁ : (reflectedTree (m + 2)).Reachable (reflectedTreeRoot₁ (m + 2))
          (reflectedTreeRight (reflectedTreeRoot₁ (m + 1))) :=
        Adj.reachable (by simp)
      intro a
      rcases eq_root_or_left_or_right a with rfl | rfl | ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact Reachable.rfl
      · exact hl₁.trans (((ih (by omega) (reflectedTreeRoot₁ (m + 1))
          (reflectedTreeRoot₂ (m + 1))).map (reflectedTreeLeftEmb m).toHom).trans
          (Adj.reachable ((reflectedTree_adj_left_root₂ _).mpr rfl)))
      · exact hl₁.trans ((ih (by omega) (reflectedTreeRoot₁ (m + 1)) x).map
          (reflectedTreeLeftEmb m).toHom)
      · exact hr₁.trans ((ih (by omega) (reflectedTreeRoot₁ (m + 1)) x).map
          (reflectedTreeRightEmb m).toHom)
    exact fun a b ↦ (to_root₁ a).symm.trans (to_root₁ b)

/-- For every `r ≥ 2`, `G_r` contains a cycle and is therefore not acyclic. -/
theorem not_isAcyclic_reflectedTree {r : ℕ} (hr : 2 ≤ r) : ¬ (reflectedTree r).IsAcyclic := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
  induction m with
  | zero =>
    intro hacyc
    have htw : (cycleGraph 4).treewidth ≤ 1 :=
      treewidth_le_one_iff_isAcyclic.mpr (reflectedTreeTwoIsoCycleGraphFour.isAcyclic_iff.mp hacyc)
    rw [treewidth_cycleGraph_four] at htw
    omega
  | succ m ih =>
    intro hacyc
    exact ih (by omega)
      (hacyc.comap (reflectedTreeLeftEmb (m + 1)).toHom (reflectedTreeLeftEmb (m + 1)).injective)

private lemma preconnected_induce_pair_or_singleton {V : Type*} {G : SimpleGraph V}
    {a b : V} (hab : G.Adj a b) (F : Set V) (hsub : F ⊆ {a, b}) :
    (G.induce F).Preconnected := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  rcases hsub hx with rfl | rfl <;> rcases hsub hy with rfl | rfl
  · exact Reachable.rfl
  · exact Adj.reachable hab
  · exact Adj.reachable hab.symm
  · exact Reachable.rfl

private lemma base_isTreeDecompositionOfWidthLe :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set (ReflectedTreeVertex 2)) (t₀ : Fin n),
      (reflectedTree 2).IsTreeDecompositionOfWidthLe T X 2 ∧
        reflectedTreeRoot₁ 2 ∈ X t₀ ∧ reflectedTreeRoot₂ 2 ∈ X t₀ := by
  let u := reflectedTreeRoot₁ 2
  let v := reflectedTreeRoot₂ 2
  let xL := reflectedTreeLeft (reflectedTreeRoot₁ 1)
  let xR := reflectedTreeRight (reflectedTreeRoot₁ 1)
  let X : Fin 2 → Set (ReflectedTreeVertex 2) := fun i ↦ if i = 0 then {u, v, xL} else {u, v, xR}
  have mem_X₀_u : u ∈ X 0 := by dsimp [X]; exact Set.mem_insert _ _
  have mem_X₀_v : v ∈ X 0 := by dsimp [X]; exact Or.inr (Set.mem_insert _ _)
  have mem_X₀_xL : xL ∈ X 0 := by dsimp [X]; exact Or.inr (Or.inr rfl)
  have mem_X₁_u : u ∈ X 1 := by dsimp [X]; exact Set.mem_insert _ _
  have mem_X₁_v : v ∈ X 1 := by dsimp [X]; exact Or.inr (Set.mem_insert _ _)
  have mem_X₁_xR : xR ∈ X 1 := by dsimp [X]; exact Or.inr (Or.inr rfl)
  refine ⟨2, pathGraph 2, X, 0,
    ⟨isTreeDecomposition_iff.mpr ⟨(isTree_pathGraph (n := 2)).mpr (by decide), ?_, ?_, ?_⟩, ?_⟩,
    mem_X₀_u, mem_X₀_v⟩
  · ext a
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases eq_root_or_left_or_right a with rfl | rfl | ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact ⟨0, mem_X₀_u⟩
    · exact ⟨0, mem_X₀_v⟩
    · cases x; exact ⟨0, mem_X₀_xL⟩
    · cases x; exact ⟨1, mem_X₁_xR⟩
  · intro a b hadj
    rcases eq_root_or_left_or_right a with rfl | rfl | ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
      rcases eq_root_or_left_or_right b with rfl | rfl | ⟨y, rfl⟩ | ⟨y, rfl⟩ <;>
      simp only [SimpleGraph.irrefl, reflectedTree_adj_root₁_left,
        reflectedTree_adj_left_root₁, reflectedTree_adj_root₁_right,
        reflectedTree_adj_right_root₁, reflectedTree_adj_root₂_left,
        reflectedTree_adj_left_root₂, reflectedTree_adj_root₂_right,
        reflectedTree_adj_right_root₂, not_reflectedTree_adj_root₁_root₂,
        not_reflectedTree_adj_root₂_root₁, not_reflectedTree_adj_left_right,
        not_reflectedTree_adj_right_left, reflectedTree_adj_left_left,
        reflectedTree_adj_right_right] at hadj
    · subst hadj; exact ⟨0, mem_X₀_u, mem_X₀_xL⟩
    · subst hadj; exact ⟨1, mem_X₁_u, mem_X₁_xR⟩
    · subst hadj; exact ⟨0, mem_X₀_v, mem_X₀_xL⟩
    · subst hadj; exact ⟨1, mem_X₁_v, mem_X₁_xR⟩
    · subst hadj; exact ⟨0, mem_X₀_xL, mem_X₀_u⟩
    · subst hadj; exact ⟨0, mem_X₀_xL, mem_X₀_v⟩
    · cases hadj
    · subst hadj; exact ⟨1, mem_X₁_xR, mem_X₁_u⟩
    · subst hadj; exact ⟨1, mem_X₁_xR, mem_X₁_v⟩
    · cases hadj
  · intro a
    refine preconnected_induce_pair_or_singleton (a := (0 : Fin 2)) (b := 1)
      (by simp [pathGraph_adj]) _ fun i _ ↦ ?_
    fin_cases i <;> simp
  · intro i
    refine ⟨Set.toFinite _, ?_⟩
    fin_cases i
    · change ({u, v, xL} : Set (ReflectedTreeVertex 2)).ncard ≤ 2 + 1
      exact (Set.ncard_insert_le _ _).trans
        (Nat.add_le_add_right ((Set.ncard_insert_le _ _).trans (by simp)) 1)
    · change ({u, v, xR} : Set (ReflectedTreeVertex 2)).ncard ≤ 2 + 1
      exact (Set.ncard_insert_le _ _).trans
        (Nat.add_le_add_right ((Set.ncard_insert_le _ _).trans (by simp)) 1)

private lemma step_isTreeDecompositionOfWidthLe {m n : ℕ} {T : SimpleGraph (Fin n)}
    {X : Fin n → Set (ReflectedTreeVertex (m + 2))} {t₀ : Fin n}
    (hTD : (reflectedTree (m + 2)).IsTreeDecompositionOfWidthLe T X 2)
    (hu₀ : reflectedTreeRoot₁ (m + 2) ∈ X t₀) (hv₀ : reflectedTreeRoot₂ (m + 2) ∈ X t₀) :
    ∃ (n' : ℕ) (T' : SimpleGraph (Fin n')) (X' : Fin n' → Set (ReflectedTreeVertex (m + 3)))
      (t₀' : Fin n'),
      (reflectedTree (m + 3)).IsTreeDecompositionOfWidthLe T' X' 2 ∧
        reflectedTreeRoot₁ (m + 3) ∈ X' t₀' ∧ reflectedTreeRoot₂ (m + 3) ∈ X' t₀' := by
  let u := reflectedTreeRoot₁ (m + 3)
  let v := reflectedTreeRoot₂ (m + 3)
  let uH := reflectedTreeRoot₁ (m + 2)
  let vH := reflectedTreeRoot₂ (m + 2)
  let B : SimpleGraph (Fin 2 ⊕ Fin n) := attachTree (pathGraph 2) T 1 t₀
  let T₀ : SimpleGraph ((Fin 2 ⊕ Fin n) ⊕ (Fin 2 ⊕ Fin n)) := attachTree B B (.inl 0) (.inl 0)
  have hB_tree : B.IsTree :=
    isTree_attachTree ((isTree_pathGraph (n := 2)).mpr (by decide)) hTD.1.isTree 1 t₀
  have hT₀_tree : T₀.IsTree := isTree_attachTree hB_tree hB_tree (.inl 0) (.inl 0)
  let bagHalf (side : ReflectedTreeVertex (m + 2) → ReflectedTreeVertex (m + 3)) :
      Fin 2 ⊕ Fin n → Set (ReflectedTreeVertex (m + 3))
    | .inl i => if i = 0 then {u, v, side uH} else {v, side uH, side vH}
    | .inr t => side '' X t
  let Y : (Fin 2 ⊕ Fin n) ⊕ (Fin 2 ⊕ Fin n) → Set (ReflectedTreeVertex (m + 3))
    | .inl z => bagHalf reflectedTreeLeft z
    | .inr z => bagHalf reflectedTreeRight z
  have hbag_inl : ∀ (side : ReflectedTreeVertex (m + 2) → ReflectedTreeVertex (m + 3))
      (i : Fin 2) (z : ReflectedTreeVertex (m + 3)),
      z ∈ bagHalf side (.inl i) ↔
        (i = 0 ∧ (z = u ∨ z = v ∨ z = side uH)) ∨
        (i = 1 ∧ (z = v ∨ z = side uH ∨ z = side vH)) := by
    intro side i z
    fin_cases i <;> simp [bagHalf]
  have hY_TD : (reflectedTree (m + 3)).IsTreeDecomposition T₀ Y := by
    refine isTreeDecomposition_iff.mpr ⟨hT₀_tree, ?_, ?_, ?_⟩
    · ext a
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      rcases eq_root_or_left_or_right a with rfl | rfl | ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact ⟨.inl (.inl 0), by simp [Y, bagHalf, u]⟩
      · exact ⟨.inl (.inl 0), by simp [Y, bagHalf, v]⟩
      · obtain ⟨t, ht⟩ := hTD.1.exists_mem_of_vertex x
        exact ⟨.inl (.inr t), ⟨x, ht, rfl⟩⟩
      · obtain ⟨t, ht⟩ := hTD.1.exists_mem_of_vertex x
        exact ⟨.inr (.inr t), ⟨x, ht, rfl⟩⟩
    · intro a b hadj
      rcases eq_root_or_left_or_right a with rfl | rfl | ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
        rcases eq_root_or_left_or_right b with rfl | rfl | ⟨y, rfl⟩ | ⟨y, rfl⟩ <;>
        simp only [SimpleGraph.irrefl, reflectedTree_adj_root₁_left,
          reflectedTree_adj_left_root₁, reflectedTree_adj_root₁_right,
          reflectedTree_adj_right_root₁, reflectedTree_adj_root₂_left,
          reflectedTree_adj_left_root₂, reflectedTree_adj_root₂_right,
          reflectedTree_adj_right_root₂, not_reflectedTree_adj_root₁_root₂,
          not_reflectedTree_adj_root₂_root₁, not_reflectedTree_adj_left_right,
          not_reflectedTree_adj_right_left, reflectedTree_adj_left_left,
          reflectedTree_adj_right_right] at hadj
      · subst hadj; exact ⟨.inl (.inl 0), by simp [Y, bagHalf, u], by simp [Y, bagHalf, uH]⟩
      · subst hadj; exact ⟨.inr (.inl 0), by simp [Y, bagHalf, u], by simp [Y, bagHalf, uH]⟩
      · subst hadj; exact ⟨.inl (.inl 1), by simp [Y, bagHalf, v], by simp [Y, bagHalf, vH]⟩
      · subst hadj; exact ⟨.inr (.inl 1), by simp [Y, bagHalf, v], by simp [Y, bagHalf, vH]⟩
      · subst hadj; exact ⟨.inl (.inl 0), by simp [Y, bagHalf, uH], by simp [Y, bagHalf, u]⟩
      · subst hadj; exact ⟨.inl (.inl 1), by simp [Y, bagHalf, vH], by simp [Y, bagHalf, v]⟩
      · obtain ⟨t, htx, hty⟩ := hTD.1.exists_bag_of_adj hadj
        exact ⟨.inl (.inr t), ⟨x, htx, rfl⟩, ⟨y, hty, rfl⟩⟩
      · subst hadj; exact ⟨.inr (.inl 0), by simp [Y, bagHalf, uH], by simp [Y, bagHalf, u]⟩
      · subst hadj; exact ⟨.inr (.inl 1), by simp [Y, bagHalf, vH], by simp [Y, bagHalf, v]⟩
      · obtain ⟨t, htx, hty⟩ := hTD.1.exists_bag_of_adj hadj
        exact ⟨.inr (.inr t), ⟨x, htx, rfl⟩, ⟨y, hty, rfl⟩⟩
    · have hroot_half : ∀ (w : ReflectedTreeVertex (m + 3))
          (side : ReflectedTreeVertex (m + 2) → ReflectedTreeVertex (m + 3)),
          (∀ y, side y ≠ w) → (B.induce {z | w ∈ bagHalf side z}).Preconnected := by
        intro w side hne
        rw [preconnected_induce_attachTree_iff]
        refine ⟨preconnected_induce_pair_or_singleton (a := (0 : Fin 2)) (b := 1)
          (by simp [pathGraph_adj]) _ (fun i _ ↦ by fin_cases i <;> simp),
          ?_, fun _ ⟨t, y, _, hy⟩ ↦ absurd hy (hne y)⟩
        rintro ⟨t, y, _, hy⟩
        exact absurd hy (hne y)
      have hcopy_half : ∀ (side : ReflectedTreeVertex (m + 2) → ReflectedTreeVertex (m + 3)),
          Function.Injective side → (∀ y b, side y ≠ Sum.inl b) →
          ∀ x : ReflectedTreeVertex (m + 2),
          (B.induce {z | side x ∈ bagHalf side z}).Preconnected := by
        intro side hinj hno_inl x
        have hF_inr : Sum.inr ⁻¹' {z | side x ∈ bagHalf side z} = {t : Fin n | x ∈ X t} := by
          ext t; simp [bagHalf, hinj.eq_iff]
        rw [preconnected_induce_attachTree_iff]
        refine ⟨preconnected_induce_pair_or_singleton (a := (0 : Fin 2)) (b := 1)
          (by simp [pathGraph_adj]) _ (fun i _ ↦ by fin_cases i <;> simp),
          ?_, fun hneL _ ↦ ?_⟩
        · rw [hF_inr]; exact hTD.1.preconnected_fiber x
        · obtain ⟨i, hi⟩ := hneL
          rw [Set.mem_preimage, Set.mem_ofPred_eq, hbag_inl] at hi
          have hxu_or_v : x = uH ∨ x = vH := by
            rcases hi with ⟨_, h1 | h2 | h3⟩ | ⟨_, h1 | h2 | h3⟩
            · exact absurd h1 (hno_inl x false)
            · exact absurd h2 (hno_inl x true)
            · exact Or.inl (hinj h3)
            · exact absurd h1 (hno_inl x true)
            · exact Or.inl (hinj h2)
            · exact Or.inr (hinj h3)
          refine ⟨?_, ?_⟩
          · rw [Set.mem_ofPred_eq, hbag_inl]
            rcases hxu_or_v with rfl | rfl
            · exact Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩
            · exact Or.inr ⟨rfl, Or.inr (Or.inr rfl)⟩
          · change x ∈ side ⁻¹' bagHalf side (Sum.inr t₀)
            simp only [Set.mem_preimage, bagHalf, Set.mem_image]
            rcases hxu_or_v with rfl | rfl
            exacts [⟨uH, hu₀, rfl⟩, ⟨vH, hv₀, rfl⟩]
      have hnot_L_bagR : ∀ (x : ReflectedTreeVertex (m + 2)) (z : Fin 2 ⊕ Fin n),
          reflectedTreeLeft x ∉ bagHalf reflectedTreeRight z := by
        intro x z hz
        rcases z with i | t
        · rw [hbag_inl] at hz
          rcases hz with ⟨_, h | h | h⟩ | ⟨_, h | h | h⟩
          exacts [(reflectedTreeRoot₁_ne_left x).symm h, (reflectedTreeRoot₂_ne_left x).symm h,
            reflectedTreeLeft_ne_right x uH h, (reflectedTreeRoot₂_ne_left x).symm h,
            reflectedTreeLeft_ne_right x uH h, reflectedTreeLeft_ne_right x vH h]
        · rcases hz with ⟨y, _, hy⟩; exact reflectedTreeLeft_ne_right x y hy.symm
      have hnot_R_bagL : ∀ (x : ReflectedTreeVertex (m + 2)) (z : Fin 2 ⊕ Fin n),
          reflectedTreeRight x ∉ bagHalf reflectedTreeLeft z := by
        intro x z hz
        rcases z with i | t
        · rw [hbag_inl] at hz
          rcases hz with ⟨_, h | h | h⟩ | ⟨_, h | h | h⟩
          exacts [(reflectedTreeRoot₁_ne_right x).symm h, (reflectedTreeRoot₂_ne_right x).symm h,
            reflectedTreeLeft_ne_right uH x h.symm, (reflectedTreeRoot₂_ne_right x).symm h,
            reflectedTreeLeft_ne_right uH x h.symm, reflectedTreeLeft_ne_right vH x h.symm]
        · rcases hz with ⟨y, _, hy⟩; exact reflectedTreeLeft_ne_right y x hy
      intro a
      rw [preconnected_induce_attachTree_iff]
      rcases eq_root_or_left_or_right a with rfl | rfl | ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact ⟨hroot_half _ reflectedTreeLeft (fun y ↦ (reflectedTreeRoot₁_ne_left y).symm),
          hroot_half _ reflectedTreeRight (fun y ↦ (reflectedTreeRoot₁_ne_right y).symm),
          fun _ _ ↦ ⟨by simp [Y, bagHalf, u], by simp [Y, bagHalf, u]⟩⟩
      · exact ⟨hroot_half _ reflectedTreeLeft (fun y ↦ (reflectedTreeRoot₂_ne_left y).symm),
          hroot_half _ reflectedTreeRight (fun y ↦ (reflectedTreeRoot₂_ne_right y).symm),
          fun _ _ ↦ ⟨by simp [Y, bagHalf, v], by simp [Y, bagHalf, v]⟩⟩
      · exact ⟨hcopy_half reflectedTreeLeft (fun _ _ h ↦ reflectedTreeLeft_inj.mp h)
            (fun _ _ h ↦ by cases h) x,
          fun ⟨z, hz⟩ ↦ (hnot_L_bagR x z hz).elim,
          fun _ ⟨z, hz⟩ ↦ (hnot_L_bagR x z hz).elim⟩
      · exact ⟨fun ⟨z, hz⟩ ↦ (hnot_R_bagL x z hz).elim,
          hcopy_half reflectedTreeRight (fun _ _ h ↦ reflectedTreeRight_inj.mp h)
            (fun _ _ h ↦ by cases h) x,
          fun ⟨z, hz⟩ _ ↦ (hnot_R_bagL x z hz).elim⟩
  have hY_bags : ∀ z, (Y z).Finite ∧ (Y z).ncard ≤ 2 + 1 := by
    rintro ((i | t) | (i | t))
    · refine ⟨Set.toFinite _, ?_⟩
      fin_cases i <;> simp only [Y, bagHalf] <;> split_ifs <;>
        exact (Set.ncard_insert_le _ _).trans
          (Nat.add_le_add_right ((Set.ncard_insert_le _ _).trans (by simp)) 1)
    · refine ⟨(hTD.2 t).1.image _, ?_⟩
      rw [Set.ncard_image_of_injective _ (fun _ _ h ↦ reflectedTreeLeft_inj.mp h)]
      exact (hTD.2 t).2
    · refine ⟨Set.toFinite _, ?_⟩
      fin_cases i <;> simp only [Y, bagHalf] <;> split_ifs <;>
        exact (Set.ncard_insert_le _ _).trans
          (Nat.add_le_add_right ((Set.ncard_insert_le _ _).trans (by simp)) 1)
    · refine ⟨(hTD.2 t).1.image _, ?_⟩
      rw [Set.ncard_image_of_injective _ (fun _ _ h ↦ reflectedTreeRight_inj.mp h)]
      exact (hTD.2 t).2
  let e : Fin (Fintype.card ((Fin 2 ⊕ Fin n) ⊕ (Fin 2 ⊕ Fin n))) ≃
      ((Fin 2 ⊕ Fin n) ⊕ (Fin 2 ⊕ Fin n)) := (Fintype.equivFin _).symm
  let iso : T₀.comap e ≃g T₀ := { toEquiv := e, map_rel_iff' := Iff.rfl }
  refine ⟨_, T₀.comap e, fun k ↦ Y (e k), e.symm (.inl (.inl 0)),
    ⟨hY_TD.comap_treeIso iso, fun k ↦ hY_bags (e k)⟩, ?_, ?_⟩
  · simp [Y, bagHalf, u]
  · simp [Y, bagHalf, v]

/-- For every `r ≥ 2`, `G_r` admits a tree decomposition of width at most `2` whose root bag
contains both root vertices `reflectedTreeRoot₁ r` and `reflectedTreeRoot₂ r`. -/
theorem exists_rooted_isTreeDecompositionOfWidthLe_reflectedTree {r : ℕ} (hr : 2 ≤ r) :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set (ReflectedTreeVertex r)) (t₀ : Fin n),
      (reflectedTree r).IsTreeDecompositionOfWidthLe T X 2 ∧
        reflectedTreeRoot₁ r ∈ X t₀ ∧ reflectedTreeRoot₂ r ∈ X t₀ := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
  induction m with
  | zero => exact base_isTreeDecompositionOfWidthLe
  | succ m ih =>
    obtain ⟨n, T, X, t₀, hTD, hu₀, hv₀⟩ := ih (by omega)
    exact step_isTreeDecompositionOfWidthLe hTD hu₀ hv₀

/-- For every `r ≥ 2`, the `r`-th reflected-tree `G_r` has exact treewidth `2`. -/
theorem treewidth_reflectedTree {r : ℕ} (hr : 2 ≤ r) : (reflectedTree r).treewidth = 2 := by
  apply le_antisymm
  · obtain ⟨n, T, X, _, hTD, _, _⟩ := exists_rooted_isTreeDecompositionOfWidthLe_reflectedTree hr
    exact treewidth_le_iff.mpr ⟨n, T, X, hTD⟩
  · by_contra! hlt
    exact not_isAcyclic_reflectedTree hr (treewidth_le_one_iff_isAcyclic.mp (by omega))

end ReflectedTreeWidth

end Papers.arxiv_2302_12106

end
