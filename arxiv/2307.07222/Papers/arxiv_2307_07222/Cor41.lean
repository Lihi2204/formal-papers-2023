module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiri Chechik, Shay Mozes, Oren Weimann,
   "Õptimal Fault-Tolerant Reachability Labeling in Planar Graphs", arXiv:2307.07222,
   https://arxiv.org/abs/2307.07222. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_07222.DecompHierarchy

import Mathlib.Tactic.Linarith

/-!
# Fault-Tolerant First-Reachability to Boundary & Separator Paths (Section 3.1, Corollary 1)

This module formalizes Section 3.1 (`main.tex` lines 230--295) of Chechik--Mozes--Weimann
(`arXiv:2307.07222`):

## Main definitions

* `Papers.arxiv_2307_07222.PathId`, `DecompTree.resolvePath`, `DecompTree.relevantPathIds`:
  pure-data path identifiers for separator paths and boundary subpaths across the decomposition
  tree, with `O(log^4 n)` relevant path identifiers per vertex.
* `Papers.arxiv_2307_07222.Cor41SLabel`, `Cor41FLabel`, `cor41SLabel`, `cor41FLabel`,
  `cor41Query`: pure-data polylogarithmic-size labeling and query for **Corollary 1** (`cor:4.1`),
  computing `firstReach G ({f}ᶜ) s P` given the labels of `s`, `f`, and `pid`.

## Main results

* `Papers.arxiv_2307_07222.cor41Query_correct`: **Corollary 1**: for any
  `s ≠ f` and any `pid ∈ DT.relevantPathIds s ∩ DT.relevantPathIds f` resolving to `P` with
  `f ∉ P.verts`, `cor41Query` returns `(dirPath P rev).firstReach ({f}ᶜ) s`.
* `Papers.arxiv_2307_07222.cor41Label_bounds`: explicit polynomial-in-`DT.depth` list-length and
  value bounds on `cor41SLabel` and `cor41FLabel`.

## References

* Shiri Chechik, Shay Mozes, Oren Weimann,
  *"Õptimal Fault-Tolerant Reachability Labeling in Planar Graphs"*, arXiv:2307.07222 (2023).
-/

public section

namespace Papers.arxiv_2307_07222

open SimpleGraph

section PathIds

variable {V : Type*} {G : Digraph V}
variable {Tri : PlanarTriangulation G.toSimpleGraphInclusive} {T : DipathSpanningTree G}

/-- Pure-data identifier for a directed path in `DT`: either the `idx`-th separator path of
`piece`, or the `idx`-th boundary subpath of `piece`. -/
inductive PathId where
  | sep (piece : PieceId) (idx : ℕ)
  | bdry (piece : PieceId) (idx : ℕ)
  deriving DecidableEq

/-- Piece identifier carried by a `PathId`. -/
@[expose] def PathId.piece : PathId → PieceId
  | .sep p _ => p
  | .bdry p _ => p

/-- Path index carried by a `PathId`. -/
@[expose] def PathId.idx : PathId → ℕ
  | .sep _ i => i
  | .bdry _ i => i

/-- Resolve a `PathId` into its concrete `DirectedPath G` in `DT`. -/
noncomputable def DecompTree.resolvePath [Finite V] (DT : DecompTree Tri T Finset.univ) :
    PathId → Option (DirectedPath G)
  | .sep p j => if hj : j < (DT.sepPaths p).length then some ((DT.sepPaths p)[j]'hj).path else none
  | .bdry p j =>
    if hj : j < (DT.bdrySubPaths p).length then some ((DT.bdrySubPaths p)[j]'hj).path else none

lemma DecompTree.resolvePath_sep [Finite V] (DT : DecompTree Tri T Finset.univ)
    {p : PieceId} {j : ℕ} (hj : j < (DT.sepPaths p).length) :
    DT.resolvePath (.sep p j) = some ((DT.sepPaths p)[j]'hj).path := by
  simp [DecompTree.resolvePath, hj]

lemma DecompTree.resolvePath_bdry [Finite V] (DT : DecompTree Tri T Finset.univ)
    {p : PieceId} {j : ℕ} (hj : j < (DT.bdrySubPaths p).length) :
    DT.resolvePath (.bdry p j) = some ((DT.bdrySubPaths p)[j]'hj).path := by
  simp [DecompTree.resolvePath, hj]

/-- All `PathId`s associated with a single ancestor piece `a`: `sepPaths a`, `bdrySubPaths a`,
and `bdrySubPaths (a ++ [true])`, `bdrySubPaths (a ++ [false])`. -/
noncomputable def DecompTree.piecePathIds [Finite V] (DT : DecompTree Tri T Finset.univ)
    (a : PieceId) : List PathId :=
  ((List.range (DT.sepPaths a).length).map (.sep a)) ++
  ((List.range (DT.bdrySubPaths a).length).map (.bdry a)) ++
  ((List.range (DT.bdrySubPaths (a ++ [true])).length).map (.bdry (a ++ [true]))) ++
  ((List.range (DT.bdrySubPaths (a ++ [false])).length).map (.bdry (a ++ [false])))

/-- All `O(log⁴ n)` relevant `PathId`s of vertex `v` (union of `piecePathIds a` over
`a ∈ ancPiecesList v`). -/
noncomputable def DecompTree.relevantPathIds [Finite V] (DT : DecompTree Tri T Finset.univ)
    (v : V) : List PathId :=
  ((DT.ancPiecesList v).flatMap DT.piecePathIds).dedup

lemma DecompTree.length_piecePathIds_le [Finite V] (DT : DecompTree Tri T Finset.univ)
    (a : PieceId) :
    (DT.piecePathIds a).length ≤
      6 * (DT.depth + 1) + 3 * (DT.depth * (6 * (DT.depth + 1)) * (4 * DT.depth + 5)) := by
  simp only [DecompTree.piecePathIds, List.length_append, List.length_map, List.length_range]
  have h1 := DT.length_sepPaths_le a
  have h2 := DT.length_bdrySubPaths_le a
  have h3 := DT.length_bdrySubPaths_le (a ++ [true])
  have h4 := DT.length_bdrySubPaths_le (a ++ [false])
  omega

lemma DecompTree.length_relevantPathIds_le [Finite V] (DT : DecompTree Tri T Finset.univ)
    (v : V) :
    (DT.relevantPathIds v).length ≤
      2 * (DT.depth + 1) *
        (6 * (DT.depth + 1) + 3 * (DT.depth * (6 * (DT.depth + 1)) * (4 * DT.depth + 5))) := by
  set B := 6 * (DT.depth + 1) + 3 * (DT.depth * (6 * (DT.depth + 1)) * (4 * DT.depth + 5))
  have hgen : ∀ (l : List PieceId), (l.flatMap DT.piecePathIds).length ≤ l.length * B := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, one_mul]
      have h1 := DT.length_piecePathIds_le a
      omega
  calc (DT.relevantPathIds v).length
      ≤ ((DT.ancPiecesList v).flatMap DT.piecePathIds).length :=
        List.Sublist.length_le (List.dedup_sublist _)
    _ ≤ (DT.ancPiecesList v).length * B := hgen _
    _ ≤ 2 * (DT.depth + 1) * B := Nat.mul_le_mul_right B (DT.length_ancPiecesList_le v)

lemma DecompTree.sep_mem_relevantPathIds [Finite V] (DT : DecompTree Tri T Finset.univ)
    {v : V} {a : PieceId} (ha : a ∈ DT.ancPieces v) {j : ℕ} (hj : j < (DT.sepPaths a).length) :
    PathId.sep a j ∈ DT.relevantPathIds v := by
  rw [DecompTree.relevantPathIds, List.mem_dedup, List.mem_flatMap]
  refine ⟨a, DT.mem_ancPieces_iff_mem_ancPiecesList.mp ha, ?_⟩
  simp only [DecompTree.piecePathIds, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inl (Or.inl (Or.inl ⟨j, hj, rfl⟩))

lemma DecompTree.bdry_mem_relevantPathIds [Finite V] (DT : DecompTree Tri T Finset.univ)
    {v : V} {a : PieceId} (ha : a ∈ DT.ancPieces v) {j : ℕ}
    (hj : j < (DT.bdrySubPaths a).length) :
    PathId.bdry a j ∈ DT.relevantPathIds v := by
  rw [DecompTree.relevantPathIds, List.mem_dedup, List.mem_flatMap]
  refine ⟨a, DT.mem_ancPieces_iff_mem_ancPiecesList.mp ha, ?_⟩
  simp only [DecompTree.piecePathIds, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inl (Or.inl (Or.inr ⟨j, hj, rfl⟩))

lemma DecompTree.child_bdry_mem_relevantPathIds [Finite V] (DT : DecompTree Tri T Finset.univ)
    {v : V} {a : PieceId} (ha : a ∈ DT.ancPieces v) (b : Bool) {j : ℕ}
    (hj : j < (DT.bdrySubPaths (a ++ [b])).length) :
    PathId.bdry (a ++ [b]) j ∈ DT.relevantPathIds v := by
  rw [DecompTree.relevantPathIds, List.mem_dedup, List.mem_flatMap]
  refine ⟨a, DT.mem_ancPieces_iff_mem_ancPiecesList.mp ha, ?_⟩
  simp only [DecompTree.piecePathIds, List.mem_append, List.mem_map, List.mem_range]
  cases b
  · exact Or.inr ⟨j, hj, rfl⟩
  · exact Or.inl (Or.inr ⟨j, hj, rfl⟩)

end PathIds

/-- Oriented digraph: `G` when `rev = false`, `revDigraph G` when `rev = true`. -/
@[expose] def dirDigraph {V : Type*} (G : Digraph V) (rev : Bool) : Digraph V :=
  match rev with
  | false => G
  | true => revDigraph G

/-- Oriented directed path matching `dirDigraph G rev`. -/
@[expose] def dirPath {V : Type*} {G : Digraph V} (P : DirectedPath G) (rev : Bool) :
    DirectedPath (dirDigraph G rev) :=
  match rev with
  | false => P
  | true => P.reverse

lemma mem_dirPath_verts {V : Type*} {G : Digraph V} {P : DirectedPath G} {rev : Bool} {v : V} :
    v ∈ (dirPath P rev).verts ↔ v ∈ P.verts := by
  cases rev <;> simp [dirPath, DirectedPath.verts_reverse]

lemma length_dirPath_verts {V : Type*} {G : Digraph V} (P : DirectedPath G) (rev : Bool) :
    (dirPath P rev).verts.length = P.verts.length := by
  cases rev <;> simp [dirPath, DirectedPath.verts_reverse]

lemma dirDigraph_false {V : Type*} (G : Digraph V) : dirDigraph G false = G := by rfl

lemma dirDigraph_true {V : Type*} (G : Digraph V) : dirDigraph G true = revDigraph G := by rfl

lemma dirDigraph_adj_or {V : Type*} {G : Digraph V} {rev : Bool} {u v : V}
    (h : (dirDigraph G rev).Adj u v) : G.Adj u v ∨ G.Adj v u := by
  cases rev
  · exact Or.inl h
  · exact Or.inr ((revDigraph_adj G u v).mp h)

lemma dirPath_verts_false {V : Type*} {G : Digraph V} (P : DirectedPath G) :
    (dirPath P false).verts = P.verts := by rfl

lemma dirPath_verts_true {V : Type*} {G : Digraph V} (P : DirectedPath G) :
    (dirPath P true).verts = P.verts.reverse := by
  simp [dirPath, DirectedPath.verts_reverse]

lemma dirPath_firstReach_false {V : Type*} {G : Digraph V} (P : DirectedPath G) (S : Set V)
    (v : V) : (dirPath P false).firstReach S v = P.firstReach S v := by rfl

lemma dirPath_firstReach_true {V : Type*} {G : Digraph V} (P : DirectedPath G) (S : Set V)
    (v : V) : (dirPath P true).firstReach S v = P.reverse.firstReach S v := by rfl

/-- Exact equivalence between `OptLe (P.firstReach S s) (P.lastReach S t)` and the reversed
first-reachability comparison `i + j + 1 ≤ P.verts.length`. -/
lemma optLe_first_last_iff_rev {V : Type*} {G : Digraph V} {S : Set V} {s t : V}
    (P : DirectedPath G) :
    OptLe (P.firstReach S s) (P.lastReach S t) ↔
      (match P.firstReach S s, P.reverse.firstReach S t with
      | some i, some j => decide (i + j + 1 ≤ P.verts.length)
      | _, _ => false) = true := by
  rw [P.lastReach_eq_map_firstReach_reverse S t]
  cases h1 : P.firstReach S s with
  | none => simp [OptLe_iff]
  | some i =>
    cases h2 : P.reverse.firstReach S t with
    | none => simp [OptLe_iff]
    | some j =>
      have hj : j < P.verts.length := by
        have := (DirectedPath.firstReach_eq_some_iff.mp h2).1
        simpa [DirectedPath.verts_reverse] using this
      simp only [Option.map_some, OptLe_iff, Option.some.injEq, decide_eq_true_eq]
      constructor
      · rintro ⟨a, b, rfl, rfl, hab⟩; omega
      · intro h; exact ⟨i, P.verts.length - 1 - j, rfl, rfl, by omega⟩

section Cor41CanonicalPath

variable {V : Type*} {G : Digraph V}

/-- The interval `I(P_sf, P, y)` of indices `i` on `P_sf` with
`P.firstReach Set.univ P_sf[i] = some y`. -/
noncomputable def sameFirstInterval (G : Digraph V) (Psf P : DirectedPath G) (y : ℕ) :
    Finset ℕ := by
  classical
  exact (Finset.range Psf.verts.length).filter fun i ↦
    ∃ hi : i < Psf.verts.length, P.firstReach Set.univ (Psf.verts[i]'hi) = some y

/-- The maximum index `u` of `sameFirstInterval G Psf P y` (if nonempty). -/
noncomputable def maxSameFirst (G : Digraph V) (Psf P : DirectedPath G) (y : ℕ) : Option ℕ :=
  if h : (sameFirstInterval G Psf P y).Nonempty then
    some ((sameFirstInterval G Psf P y).max' h)
  else none

lemma maxSameFirst_eq_some_iff {Psf P : DirectedPath G} {y u : ℕ} :
    maxSameFirst G Psf P y = some u ↔
      ∃ hu : u < Psf.verts.length,
        P.firstReach Set.univ (Psf.verts[u]'hu) = some y ∧
        ∀ i, ∀ hi : i < Psf.verts.length,
          P.firstReach Set.univ (Psf.verts[i]'hi) = some y → i ≤ u := by
  classical
  by_cases hne : (sameFirstInterval G Psf P y).Nonempty
  · simp only [maxSameFirst, hne, ↓reduceDIte, Option.some.injEq]
    constructor
    · rintro rfl
      have hm := Finset.mem_filter.mp (Finset.max'_mem _ hne)
      obtain ⟨hu, hfu⟩ := hm.2
      exact ⟨hu, hfu, fun i hi hfi ↦ Finset.le_max' _ i
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi, hfi⟩)⟩
    · rintro ⟨hu, hfu, hmax⟩
      have hu_in : u ∈ sameFirstInterval G Psf P y :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu, hu, hfu⟩
      have hm := Finset.mem_filter.mp (Finset.max'_mem _ hne)
      exact le_antisymm (hmax _ hm.2.1 hm.2.2) (Finset.le_max' _ u hu_in)
  · simp only [maxSameFirst, hne, ↓reduceDIte, reduceCtorEq, false_iff]
    rintro ⟨hu, hfu, _⟩
    exact hne ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu, hu, hfu⟩⟩

/-- Canonical fixed simple path `S_path(P_sf, P, y)` in `G` from `P_sf[u]` (where `u = max I`)
to `P[y]` (`[]` if `maxSameFirst = none` or `y ≥ P.verts.length`). Because it depends ONLY on
`(G, P_sf, P, y)`, both `s` and `f` choose the exact same path `S_path`. -/
noncomputable def canonicalSuffixPath (G : Digraph V) (Psf P : DirectedPath G) (y : ℕ) : List V :=
  match h : maxSameFirst G Psf P y with
  | none => []
  | some u =>
    if hy : y < P.verts.length then
      have hu := (maxSameFirst_eq_some_iff.mp h).1
      have hfu := (maxSameFirst_eq_some_iff.mp h).2.1
      have hreach : ReachableIn G Set.univ (Psf.verts[u]'hu) (P.verts[y]'hy) := by
        obtain ⟨_, hr, _⟩ := DirectedPath.firstReach_eq_some_iff.mp hfu
        exact hr
      (reachableIn_iff_exists_simple_list.mp hreach).choose
    else []

lemma canonicalSuffixPath_spec {Psf P : DirectedPath G} {y u : ℕ}
    (hmax : maxSameFirst G Psf P y = some u) (hy : y < P.verts.length) :
    let S := canonicalSuffixPath G Psf P y
    have hu : u < Psf.verts.length := (maxSameFirst_eq_some_iff.mp hmax).1
    S.Nodup ∧ S.IsChain G.Adj ∧ S.head? = some (Psf.verts[u]'hu) ∧
      S.getLast? = some (P.verts[y]'hy) := by
  classical
  have hu : u < Psf.verts.length := (maxSameFirst_eq_some_iff.mp hmax).1
  have hfu := (maxSameFirst_eq_some_iff.mp hmax).2.1
  have hreach : ReachableIn G Set.univ (Psf.verts[u]'hu) (P.verts[y]'hy) := by
    obtain ⟨_, hr, _⟩ := DirectedPath.firstReach_eq_some_iff.mp hfu; exact hr
  have hspec := (reachableIn_iff_exists_simple_list.mp hreach).choose_spec
  have hS_eq : canonicalSuffixPath G Psf P y =
      (reachableIn_iff_exists_simple_list.mp hreach).choose := by
    unfold canonicalSuffixPath
    split
    · rename_i hnone; rw [hmax] at hnone; simp at hnone
    · rename_i u' hu'
      have hu_eq : u' = u := Option.some.inj (hu'.symm.trans hmax)
      subst hu_eq
      simp only [hy, ↓reduceDIte]
  rw [hS_eq]
  exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1⟩

/-- If `z ∈ S` and `f ∈ S` for a `Nodup` directed path `S` from `a` to `b` with `z ≠ f`, then
either `a` reaches `z` in `G \ {f}` (if `z` precedes `f` on `S`), or `z` reaches `b` in `G \ {f}`
(if `f` precedes `z` on `S`). -/
lemma split_nodup_chain_at_fault {S : List V} {a b z f : V}
    (hnd : S.Nodup) (hch : S.IsChain G.Adj)
    (hh : S.head? = some a) (hl : S.getLast? = some b)
    (hz : z ∈ S) (hf : f ∈ S) (hzf : z ≠ f) :
    FTReachable G a z f ∨ FTReachable G z b f := by
  obtain ⟨iz, hiz, rfl⟩ := List.getElem_of_mem hz
  obtain ⟨if_, hif, rfl⟩ := List.getElem_of_mem hf
  have hne : iz ≠ if_ := fun heq ↦ hzf (by congr 1)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · left
    rw [ftReachable_iff, reachableIn_iff_exists_list]
    have hlen_t : (S.take (iz + 1)).length = iz + 1 := by
      rw [List.length_take, Nat.min_eq_left (by omega)]
    refine ⟨S.take (iz + 1), ?_, ?_, ?_, fun w hw heq ↦ ?_⟩
    · rw [List.isChain_iff_getElem] at hch ⊢
      intro m hm; rw [hlen_t] at hm; simp only [List.getElem_take]; exact hch m (by omega)
    · rw [List.head?_take, ite_eq_right_iff.mpr (fun _ ↦ by omega), hh]
    · rw [List.getLast?_eq_getElem?, hlen_t, Nat.add_sub_cancel,
        List.getElem?_eq_getElem (by omega : iz < (S.take (iz + 1)).length), List.getElem_take]
    · obtain ⟨m, hm, hwm⟩ := List.getElem_of_mem hw
      rw [hlen_t] at hm; rw [List.getElem_take] at hwm
      have := (List.Nodup.getElem_inj_iff hnd).mp (hwm.trans heq)
      omega
  · right
    rw [ftReachable_iff, reachableIn_iff_exists_list]
    refine ⟨S.drop iz, ?_, ?_, ?_, fun w hw heq ↦ ?_⟩
    · rw [List.isChain_iff_getElem] at hch ⊢
      intro m hm; simp only [List.length_drop] at hm; simp only [List.getElem_drop]
      simpa [Nat.add_assoc] using hch (iz + m) (by omega)
    · rw [List.head?_drop, List.getElem?_eq_getElem hiz]
    · rw [List.getLast?_drop, ite_eq_right_iff.mpr (fun _ ↦ by omega), hl]
    · obtain ⟨m, hm, hwm⟩ := List.getElem_of_mem hw
      simp only [List.length_drop] at hm; simp only [List.getElem_drop] at hwm
      have := (List.Nodup.getElem_inj_iff hnd).mp (hwm.trans heq)
      omega

end Cor41CanonicalPath

section Cor41Labeling

variable {V : Type*} {G : Digraph V}
variable {Tri : PlanarTriangulation G.toSimpleGraphInclusive} {T : DipathSpanningTree G}

/-- Pure-data entry stored by source `s` for `(P_sf, P)` where `P_sf = .bdry hsf j`
(`hsf ∈ ancPieces s`) and `P ∈ relevantPathIds s`:
`(hsf, j, P_id, firstInHsf, inI, firstAvoidS)`. -/
structure Cor41SEntry where
  /-- Ancestor piece `H_{sf}` whose boundary subpath `P_{sf}` is indexed. -/
  hsf : PieceId
  /-- Index of `P_{sf}` in `DT.bdrySubPaths hsf`. -/
  psfIdx : ℕ
  /-- Target path identifier `P ∈ relevantPathIds s`. -/
  targetPid : PathId
  /-- First index on `P_{sf}` reachable from `s` inside `H_{sf}`. -/
  firstInHsf : Option ℕ
  /-- Whether `P_{sf}[firstInHsf]` lies in the same-first interval `I(P_{sf}, P, y)`. -/
  inI : Bool
  /-- First index on `P` reachable from `s` avoiding `S_path(P_{sf}, P, y)`. -/
  firstAvoidS : Option ℕ
  deriving DecidableEq

/-- Pure-data entry stored by fault `f` for `(P_sf, P)` where `P_sf = .bdry hsf j`
(`hsf = a ++ [b]` for `a ∈ ancPieces f`) and `P ∈ relevantPathIds f`:
`(hsf, j, P_id, fOnS, ftPrefixEnd, firstFromU)`. -/
structure Cor41FEntry where
  /-- Child piece `H_{sf}` of an ancestor of `f`. -/
  hsf : PieceId
  /-- Index of `P_{sf}` in `DT.bdrySubPaths hsf`. -/
  psfIdx : ℕ
  /-- Target path identifier `P ∈ relevantPathIds f`. -/
  targetPid : PathId
  /-- Whether `f` lies on `S_path(P_{sf}, P, y)`. -/
  fOnS : Bool
  /-- Maximum index `j ∈ I(P_{sf}, P, y)` reaching `P[y]` in `G \ {f}`. -/
  ftPrefixEnd : Option ℕ
  /-- First index on `P` reachable in `G \ {f}` from `P_{sf}[max I]`. -/
  firstFromU : Option ℕ
  deriving DecidableEq

/-- Pure-data polylogarithmic-size source label for Corollary 1 (`cor:4.1`). -/
structure Cor41SLabel where
  /-- Integer identifier of the source vertex. -/
  vertId : ℕ
  /-- Ancestor pieces of `s` in the decomposition tree. -/
  ancPieces : List PieceId
  /-- Explicit table for `f ∈ explicitPeers s`: `(vertId f, pid, firstReach G {f}ᶜ s P)`. -/
  explicit : List (ℕ × PathId × Option ℕ)
  /-- Global non-faulty first reachability: `(pid, firstReach G Set.univ s P)`. -/
  firstGlobal : List (PathId × Option ℕ)
  /-- Piece-local first reachability: `(hsf, pid, firstReach G (DT.pieceVerts hsf) s P)`. -/
  firstInPiece : List (PieceId × PathId × Option ℕ)
  /-- Pair entries `(P_sf, P)` for Case 1 / Case 2(a). -/
  pairEntries : List Cor41SEntry
  deriving DecidableEq

/-- Pure-data polylogarithmic-size fault label for Corollary 1 (`cor:4.1`). -/
structure Cor41FLabel where
  /-- Integer identifier of the fault vertex. -/
  vertId : ℕ
  /-- Ancestor pieces of `f` in the decomposition tree. -/
  ancPieces : List PieceId
  /-- Explicit table for `s ∈ explicitPeers f`: `(vertId s, pid, firstReach G {f}ᶜ s P)`. -/
  explicit : List (ℕ × PathId × Option ℕ)
  /-- Global non-faulty first reachability: `(pid, firstReach G Set.univ f P)`. -/
  firstGlobal : List (PathId × Option ℕ)
  /-- Pair entries `(P_sf, P)` for Case 1 / Case 2(b). -/
  pairEntries : List Cor41FEntry
  deriving DecidableEq

/-- Maximum `j ∈ sameFirstInterval G Psf P y` such that `FTReachable G Psf[j] P[y] f`. -/
noncomputable def ftPrefixEndOf (G : Digraph V) (Psf P : DirectedPath G) (y : ℕ) (f : V) :
    Option ℕ := by
  classical
  exact if hy : y < P.verts.length then
    let good := (sameFirstInterval G Psf P y).filter fun j ↦
      ∃ hj : j < Psf.verts.length, FTReachable G (Psf.verts[j]'hj) (P.verts[y]'hy) f
    if hne : good.Nonempty then some (good.max' hne) else none
  else none

/-- Construct the Corollary 1 source label `cor41SLabel DT vid s`. -/
noncomputable def cor41SLabel [Fintype V] (DT : DecompTree Tri T Finset.univ)
    (vid : V ≃ Fin (Fintype.card V)) (rev : Bool) (s : V) : Cor41SLabel := by
  classical
  exact {
    vertId := (vid s).val
    ancPieces := DT.ancPiecesList s
    explicit := (DT.explicitPeers s).toList.flatMap fun f ↦
      (DT.relevantPathIds s).map fun pid ↦
        match DT.resolvePath pid with
        | none => ((vid f).val, pid, none)
        | some P => ((vid f).val, pid, (dirPath P rev).firstReach ({f}ᶜ : Set V) s)
    firstGlobal := (DT.relevantPathIds s).map fun pid ↦
      match DT.resolvePath pid with
      | none => (pid, none)
      | some P => (pid, (dirPath P rev).firstReach Set.univ s)
    firstInPiece := (DT.ancPiecesList s).flatMap fun a ↦
      (DT.relevantPathIds s).map fun pid ↦
        match DT.resolvePath pid with
        | none => (a, pid, none)
        | some P => (a, pid, (dirPath P rev).firstReach (DT.pieceVerts a : Set V) s)
    pairEntries := (DT.ancPiecesList s).flatMap fun hsf ↦
      (List.finRange (DT.bdrySubPaths hsf).length).flatMap fun j ↦
        let Psf := dirPath ((DT.bdrySubPaths hsf)[j.val]'j.isLt).path rev
        let i0 := Psf.firstReach (DT.pieceVerts hsf : Set V) s
        (DT.relevantPathIds s).map fun pid ↦
          match DT.resolvePath pid with
          | none => ⟨hsf, j.val, pid, i0, false, none⟩
          | some P =>
            let Pe := dirPath P rev
            match Pe.firstReach Set.univ s with
            | none => ⟨hsf, j.val, pid, i0, false, none⟩
            | some y =>
              let inI : Bool := match i0 with
                | none => false
                | some idx =>
                  if hidx : idx < Psf.verts.length then
                    decide (Pe.firstReach Set.univ (Psf.verts[idx]'hidx) = some y)
                  else false
              let Spath := canonicalSuffixPath (dirDigraph G rev) Psf Pe y
              let fAvoid := Pe.firstReach {w | w ∉ Spath} s
              ⟨hsf, j.val, pid, i0, inI, fAvoid⟩ }

/-- Construct the Corollary 1 fault label `cor41FLabel DT vid f`. -/
noncomputable def cor41FLabel [Fintype V] (DT : DecompTree Tri T Finset.univ)
    (vid : V ≃ Fin (Fintype.card V)) (rev : Bool) (f : V) : Cor41FLabel := by
  classical
  exact {
    vertId := (vid f).val
    ancPieces := DT.ancPiecesList f
    explicit := (DT.explicitPeers f).toList.flatMap fun s ↦
      (DT.relevantPathIds f).map fun pid ↦
        match DT.resolvePath pid with
        | none => ((vid s).val, pid, none)
        | some P => ((vid s).val, pid, (dirPath P rev).firstReach ({f}ᶜ : Set V) s)
    firstGlobal := (DT.relevantPathIds f).map fun pid ↦
      match DT.resolvePath pid with
      | none => (pid, none)
      | some P => (pid, (dirPath P rev).firstReach Set.univ f)
    pairEntries := (DT.ancPiecesList f).flatMap fun a ↦
      ([true, false]).flatMap fun b ↦
        let hsf := a ++ [b]
        (List.finRange (DT.bdrySubPaths hsf).length).flatMap fun j ↦
          let Psf := dirPath ((DT.bdrySubPaths hsf)[j.val]'j.isLt).path rev
          (DT.relevantPathIds f).map fun pid ↦
            match DT.resolvePath pid with
            | none => ⟨hsf, j.val, pid, false, none, none⟩
            | some P =>
              let Pe := dirPath P rev
              match Pe.firstReach Set.univ f with
              | none => ⟨hsf, j.val, pid, false, none, none⟩
              | some y =>
                let Spath := canonicalSuffixPath (dirDigraph G rev) Psf Pe y
                let fOnS : Bool := decide (f ∈ Spath)
                let ftPref := ftPrefixEndOf (dirDigraph G rev) Psf Pe y f
                let fFromU : Option ℕ := match maxSameFirst (dirDigraph G rev) Psf Pe y with
                  | none => none
                  | some u =>
                    if hu : u < Psf.verts.length then
                      Pe.firstReach ({f}ᶜ : Set V) (Psf.verts[u]'hu)
                    else none
                ⟨hsf, j.val, pid, fOnS, ftPref, fFromU⟩ }

/-- Pure-data Corollary 1 query (`main.tex` L243--294): given `Cor41SLabel ls` of `s`,
`Cor41FLabel lf` of `f`, and `pid : PathId`, returns `P.firstReach ({f}ᶜ) s`. -/
@[expose] def cor41Query (ls : Cor41SLabel) (lf : Cor41FLabel) (pid : PathId) : Option ℕ :=
  -- 1. Check explicit tables (`f ∈ explicitPeers s` or `s ∈ explicitPeers f`)
  match ls.explicit.find? fun e ↦ e.1 == lf.vertId && e.2.1 == pid with
  | some e => e.2.2
  | none =>
    match lf.explicit.find? fun e ↦ e.1 == ls.vertId && e.2.1 == pid with
    | some e => e.2.2
    | none =>
      -- 2. Compare `first_G(s, P)` vs `first_G(f, P)`
      let fs := (ls.firstGlobal.find? fun e ↦ e.1 == pid).bind Prod.snd
      let ff := (lf.firstGlobal.find? fun e ↦ e.1 == pid).bind Prod.snd
      if fs != ff then fs
      else
        match fs with
        | none => none
        | some y =>
          -- 3. Find leafmost common ancestor piece `hsf'` and child `hsf = hsf' ++ [b_s]`
          match selectHsf ls.ancPieces lf.ancPieces [] with
          | none => none
          | some (hsf', b_s) =>
            let hsf := hsf' ++ [b_s]
            -- 4. Check if `s` already reaches `P[y]` inside `DT.pieceVerts hsf` (which avoids `f`)!
            let fLocal := (ls.firstInPiece.find? fun e ↦
              e.1 == hsf && e.2.1 == pid).bind (fun e ↦ e.2.2)
            if fLocal == some y then some y
            else
              -- 5. Inspect all active `P_sf ∈ DT.bdrySubPaths hsf` for `pid`!
              let active := ls.pairEntries.filter fun e ↦
                e.hsf == hsf && e.targetPid == pid && e.inI
              -- Check Case 1: does ANY active `P_sf` certify `FTReachable G s P[y] f`?
              let certY := active.any fun es ↦
                match lf.pairEntries.find? fun ef ↦
                    ef.hsf == hsf && ef.psfIdx == es.psfIdx && ef.targetPid == pid with
                | none => false
                | some ef => !ef.fOnS || optLeBool es.firstInHsf ef.ftPrefixEnd
              if certY then some y
              else
                -- Case 2: pick the first active `P_sf` and return `optMin firstAvoidS firstFromU`!
                match active with
                | [] => none
                | es :: _ =>
                  let candB := match lf.pairEntries.find? fun ef ↦
                      ef.hsf == hsf && ef.psfIdx == es.psfIdx && ef.targetPid == pid with
                    | none => none
                    | some ef => ef.firstFromU
                  optMin es.firstAvoidS candB

/-- Helper: if `s ∈ DT.pieceVerts p` and `ReachableIn G W s t` yet
`¬ ReachableIn G (W ∩ DT.pieceVerts p) s t`, then the path hits `DT.bdry p` at some vertex `w`
with prefix `s ⇝ w` in `W ∩ DT.pieceVerts p` and suffix `w ⇝ t` in `W`. -/
lemma exists_bdry_split_of_not_reachableIn_pieceVerts [Finite V]
    (DT : DecompTree Tri T Finset.univ) {p : PieceId} (hp : p ∈ DT.allPieces)
    (rev : Bool) {W : Set V} {s t : V} (hs_p : s ∈ DT.pieceVerts p)
    (hreach : ReachableIn (dirDigraph G rev) W s t)
    (hnot : ¬ ReachableIn (dirDigraph G rev) (W ∩ (DT.pieceVerts p : Set V)) s t) :
    ∃ w ∈ DT.bdry p,
      ReachableIn (dirDigraph G rev) (W ∩ (DT.pieceVerts p : Set V)) s w ∧
      ReachableIn (dirDigraph G rev) W w t := by
  classical
  by_cases hs_b : s ∈ DT.bdry p
  · exact ⟨s, hs_b, reachableIn_refl ⟨hreach.left_mem, hs_p⟩, hreach⟩
  · have hs_int : s ∈ DT.interior p := DT.mem_interior_iff_notMem_bdry.mpr ⟨hs_p, hs_b⟩
    obtain ⟨l, hch, hh, hl, hW⟩ := reachableIn_iff_exists_list.mp hreach
    have hne : l ≠ [] := fun h0 ↦ by simp [h0] at hh
    have hhead : l.head hne = s := by
      have := List.head?_eq_some_head hne; rw [hh] at this; exact Option.some.inj this.symm
    have hexit : ∃ k, ∃ hk : k < l.length, l[k]'hk ∉ DT.interior p := by
      by_contra hall
      push Not at hall
      apply hnot
      rw [reachableIn_iff_exists_list]
      refine ⟨l, hch, hh, hl, fun x hx ↦ ⟨hW x hx, ?_⟩⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      exact DT.interior_subset_pieceVerts p (hall k hk)
    have hexit_step : ∃ (k : ℕ) (hk : k < l.length),
        0 < k ∧ l[k]'hk ∈ DT.bdry p ∧
        ∀ i, ∀ hi : i < k, l[i]'(lt_trans hi hk) ∈ DT.interior p := by
      let k := Nat.find hexit
      obtain ⟨hk, hk_not⟩ := Nat.find_spec hexit
      have hk0 : 0 < k := by
        by_contra h0; have : k = 0 := by omega
        have : l[k]'hk = l.head hne := by rw [List.head_eq_getElem_zero]; congr 1
        exact hk_not (this ▸ hhead.symm ▸ hs_int)
      have hprev_in : l[k - 1]'(by omega) ∈ DT.interior p := by
        by_contra hnot'; exact Nat.find_min hexit (show k - 1 < k by omega) ⟨by omega, hnot'⟩
      have hadj : (dirDigraph G rev).Adj (l[k - 1]'(by omega)) (l[k]'hk) := by
        have := List.isChain_iff_getElem.mp hch (k - 1) (by omega)
        simpa [Nat.sub_add_cancel hk0] using this
      have hadj_or : G.Adj (l[k - 1]'(by omega)) (l[k]'hk) ∨
        G.Adj (l[k]'hk) (l[k - 1]'(by omega)) := by
        cases rev
        · exact Or.inl hadj
        · exact Or.inr ((revDigraph_adj G _ _).mp hadj)
      have hmem_verts : l[k]'hk ∈ DT.pieceVerts p :=
        DT.adj_in_pieceVerts_of_mem_interior hp hprev_in hadj_or
      have hmem_bdry : l[k]'hk ∈ DT.bdry p := by
        by_contra hnb; exact hk_not (DT.mem_interior_iff_notMem_bdry.mpr ⟨hmem_verts, hnb⟩)
      exact ⟨k, hk, hk0, hmem_bdry, fun i hi ↦ by
        by_contra hnot'; exact Nat.find_min hexit hi ⟨lt_trans hi hk, hnot'⟩⟩
    obtain ⟨k, hk, _, hk_bdry, hbefore⟩ := hexit_step
    refine ⟨l[k]'hk, hk_bdry, ?_, ?_⟩
    · rw [reachableIn_iff_exists_list]
      have hlen_t : (l.take (k + 1)).length = k + 1 := by
        rw [List.length_take, Nat.min_eq_left (by omega)]
      refine ⟨l.take (k + 1), ?_, ?_, ?_, fun x hx ↦ ?_⟩
      · rw [List.isChain_iff_getElem] at hch ⊢
        intro m hm; rw [hlen_t] at hm; simp only [List.getElem_take]; exact hch m (by omega)
      · rw [List.head?_take, ite_eq_right_iff.mpr (fun _ ↦ by omega), hh]
      · rw [List.getLast?_eq_getElem?, hlen_t, Nat.add_sub_cancel,
          List.getElem?_eq_getElem (by omega : k < (l.take (k + 1)).length), List.getElem_take]
      · refine ⟨hW x (List.mem_of_mem_take hx), ?_⟩
        obtain ⟨m, hm, hxm⟩ := List.getElem_of_mem hx
        rw [hlen_t] at hm; rw [List.getElem_take] at hxm
        by_cases hmk : m = k
        · subst hmk; rw [← hxm]; exact (DT.mem_bdry_iff.mp hk_bdry).1
        · rw [← hxm]; exact DT.interior_subset_pieceVerts p (hbefore m (by omega))
    · rw [reachableIn_iff_exists_list]
      refine ⟨l.drop k, ?_, ?_, ?_, fun x hx ↦ hW x (List.mem_of_mem_drop hx)⟩
      · rw [List.isChain_iff_getElem] at hch ⊢
        intro m hm; simp only [List.length_drop] at hm; simp only [List.getElem_drop]
        simpa [Nat.add_assoc] using hch (k + m) (by omega)
      · rw [List.head?_drop, List.getElem?_eq_getElem hk]
      · rw [List.getLast?_drop, ite_eq_right_iff.mpr (fun _ ↦ by omega), hl]

/-- **Corollary 1 (`\label{cor:4.1}`, `main.tex` L291--294)**: exact correctness of `cor41Query`
for any `s, f` and any `pid ∈ DT.relevantPathIds s ∩ DT.relevantPathIds f` resolving to `P`. -/
theorem cor41Query_correct [Fintype V] (DT : DecompTree Tri T Finset.univ)
    (vid : V ≃ Fin (Fintype.card V)) (rev : Bool) {s f : V}
    {pid : PathId} {P : DirectedPath G}
    (hres : DT.resolvePath pid = some P)
    (hpid_s : pid ∈ DT.relevantPathIds s) (hpid_f : pid ∈ DT.relevantPathIds f) :
    cor41Query (cor41SLabel DT vid rev s) (cor41FLabel DT vid rev f) pid =
      (dirPath P rev).firstReach ({f}ᶜ : Set V) s := by
  classical
  set Ge := dirDigraph G rev
  set Pe := dirPath P rev
  -- Lookup lemmas for the deterministic tables in `cor41SLabel` and `cor41FLabel`
  have hfind_expS : ∀ w : V,
      ((cor41SLabel DT vid rev s).explicit.find? fun e ↦ e.1 == (vid w).val && e.2.1 == pid) =
        if w ∈ DT.explicitPeers s then some ((vid w).val, pid, Pe.firstReach ({w}ᶜ : Set V) s)
        else none := by
    intro w
    by_cases hw : w ∈ DT.explicitPeers s
    · simp only [hw, ↓reduceIte]
      have hmem : ((vid w).val, pid, Pe.firstReach ({w}ᶜ : Set V) s) ∈
          (cor41SLabel DT vid rev s).explicit := by
        simp only [cor41SLabel, List.mem_flatMap, Finset.mem_toList, List.mem_map]
        exact ⟨w, hw, pid, hpid_s, by simp [hres, Pe]⟩
      cases hf : (cor41SLabel DT vid rev s).explicit.find?
          (fun e ↦ e.1 == (vid w).val && e.2.1 == pid) with
      | none => have := List.find?_eq_none.mp hf _ hmem; simp at this
      | some e =>
        have he_mem := List.mem_of_find?_eq_some hf
        have he_pred := List.find?_some hf
        simp only [Bool.and_eq_true, beq_iff_eq] at he_pred
        simp only [cor41SLabel, List.mem_flatMap, Finset.mem_toList, List.mem_map] at he_mem
        obtain ⟨w', _, pid', _, heq⟩ := he_mem
        cases hres' : DT.resolvePath pid' with
        | none =>
          simp only [hres'] at heq
          have hpid_eq : pid' = pid := (congrArg (fun x ↦ x.2.1) heq).trans he_pred.2
          rw [hpid_eq, hres] at hres'; simp at hres'
        | some P' =>
          simp only [hres'] at heq
          have hw_eq : w' = w := vid.injective (Fin.ext ((congrArg Prod.fst heq).trans he_pred.1))
          have hpid_eq : pid' = pid := (congrArg (fun x ↦ x.2.1) heq).trans he_pred.2
          subst hw_eq; subst hpid_eq
          rw [hres] at hres'; have hPeq := Option.some.inj hres'; subst hPeq
          exact congrArg some heq.symm
    · simp only [hw, ↓reduceIte]
      cases hf : (cor41SLabel DT vid rev s).explicit.find?
          (fun e ↦ e.1 == (vid w).val && e.2.1 == pid) with
      | none => rfl
      | some e =>
        exfalso
        have he_mem := List.mem_of_find?_eq_some hf
        have he_pred := List.find?_some hf
        simp only [Bool.and_eq_true, beq_iff_eq] at he_pred
        simp only [cor41SLabel, List.mem_flatMap, Finset.mem_toList, List.mem_map] at he_mem
        obtain ⟨w', hw', pid', _, heq⟩ := he_mem
        have hw_eq : w' = w := by
          cases hr' : DT.resolvePath pid' <;> simp only [hr'] at heq <;>
            exact vid.injective (Fin.ext ((congrArg Prod.fst heq).trans he_pred.1))
        exact hw (hw_eq ▸ hw')
  have hfind_expF : ∀ w : V,
      ((cor41FLabel DT vid rev f).explicit.find? fun e ↦ e.1 == (vid w).val && e.2.1 == pid) =
        if w ∈ DT.explicitPeers f then some ((vid w).val, pid, Pe.firstReach ({f}ᶜ : Set V) w)
        else none := by
    intro w
    by_cases hw : w ∈ DT.explicitPeers f
    · simp only [hw, ↓reduceIte]
      have hmem : ((vid w).val, pid, Pe.firstReach ({f}ᶜ : Set V) w) ∈
          (cor41FLabel DT vid rev f).explicit := by
        simp only [cor41FLabel, List.mem_flatMap, Finset.mem_toList, List.mem_map]
        exact ⟨w, hw, pid, hpid_f, by simp [hres, Pe]⟩
      cases hf : (cor41FLabel DT vid rev f).explicit.find?
          (fun e ↦ e.1 == (vid w).val && e.2.1 == pid) with
      | none => have := List.find?_eq_none.mp hf _ hmem; simp at this
      | some e =>
        have he_mem := List.mem_of_find?_eq_some hf
        have he_pred := List.find?_some hf
        simp only [Bool.and_eq_true, beq_iff_eq] at he_pred
        simp only [cor41FLabel, List.mem_flatMap, Finset.mem_toList, List.mem_map] at he_mem
        obtain ⟨w', _, pid', _, heq⟩ := he_mem
        cases hres' : DT.resolvePath pid' with
        | none =>
          simp only [hres'] at heq
          have hpid_eq : pid' = pid := (congrArg (fun x ↦ x.2.1) heq).trans he_pred.2
          rw [hpid_eq, hres] at hres'; simp at hres'
        | some P' =>
          simp only [hres'] at heq
          have hw_eq : w' = w := vid.injective (Fin.ext ((congrArg Prod.fst heq).trans he_pred.1))
          have hpid_eq : pid' = pid := (congrArg (fun x ↦ x.2.1) heq).trans he_pred.2
          subst hw_eq; subst hpid_eq
          rw [hres] at hres'; have hPeq := Option.some.inj hres'; subst hPeq
          exact congrArg some heq.symm
    · simp only [hw, ↓reduceIte]
      cases hf : (cor41FLabel DT vid rev f).explicit.find?
          (fun e ↦ e.1 == (vid w).val && e.2.1 == pid) with
      | none => rfl
      | some e =>
        exfalso
        have he_mem := List.mem_of_find?_eq_some hf
        have he_pred := List.find?_some hf
        simp only [Bool.and_eq_true, beq_iff_eq] at he_pred
        simp only [cor41FLabel, List.mem_flatMap, Finset.mem_toList, List.mem_map] at he_mem
        obtain ⟨w', hw', pid', _, heq⟩ := he_mem
        have hw_eq : w' = w := by
          cases hr' : DT.resolvePath pid' <;> simp only [hr'] at heq <;>
            exact vid.injective (Fin.ext ((congrArg Prod.fst heq).trans he_pred.1))
        exact hw (hw_eq ▸ hw')
  -- Check explicit peer cases first!
  unfold cor41Query
  change (match (cor41SLabel DT vid rev s).explicit.find?
      (fun e ↦ e.1 == (vid f).val && e.2.1 == pid) with | some e => e.2.2 | none => _) = _
  rw [hfind_expS f]
  by_cases hf_exp : f ∈ DT.explicitPeers s
  · simp [hf_exp]
  simp only [hf_exp, ↓reduceIte]
  change (match (cor41FLabel DT vid rev f).explicit.find?
      (fun e ↦ e.1 == (vid s).val && e.2.1 == pid) with | some e => e.2.2 | none => _) = _
  rw [hfind_expF s]
  by_cases hs_exp : s ∈ DT.explicitPeers f
  · simp [hs_exp]
  simp only [hs_exp, ↓reduceIte]
  -- Now neither `f ∈ explicitPeers s` nor `s ∈ explicitPeers f`!
  -- Lookup `firstGlobal` for `s` and `f`:
  have hfg_s : ((cor41SLabel DT vid rev s).firstGlobal.find? fun e ↦ e.1 == pid).bind Prod.snd =
      Pe.firstReach Set.univ s := by
    have hmem : (pid, Pe.firstReach Set.univ s) ∈ (cor41SLabel DT vid rev s).firstGlobal :=
      List.mem_map.mpr ⟨pid, hpid_s, by simp [hres, Pe]⟩
    cases hf : (cor41SLabel DT vid rev s).firstGlobal.find? (fun e ↦ e.1 == pid) with
    | none => have := List.find?_eq_none.mp hf _ hmem; simp at this
    | some e =>
      have he_mem := List.mem_of_find?_eq_some hf
      have he_eq : e.1 = pid := by simpa only [beq_iff_eq] using List.find?_some hf
      obtain ⟨pid', _, hmap⟩ := List.mem_map.mp he_mem
      have hpid_eq : pid' = pid := by
        cases hr' : DT.resolvePath pid' <;> simp only [hr'] at hmap <;>
          exact (congrArg Prod.fst hmap).trans he_eq
      subst hpid_eq; simp only [hres] at hmap; rw [← hmap]; rfl
  have hfg_f : ((cor41FLabel DT vid rev f).firstGlobal.find? fun e ↦ e.1 == pid).bind Prod.snd =
      Pe.firstReach Set.univ f := by
    have hmem : (pid, Pe.firstReach Set.univ f) ∈ (cor41FLabel DT vid rev f).firstGlobal :=
      List.mem_map.mpr ⟨pid, hpid_f, by simp [hres, Pe]⟩
    cases hf : (cor41FLabel DT vid rev f).firstGlobal.find? (fun e ↦ e.1 == pid) with
    | none => have := List.find?_eq_none.mp hf _ hmem; simp at this
    | some e =>
      have he_mem := List.mem_of_find?_eq_some hf
      have he_eq : e.1 = pid := by simpa only [beq_iff_eq] using List.find?_some hf
      obtain ⟨pid', _, hmap⟩ := List.mem_map.mp he_mem
      have hpid_eq : pid' = pid := by
        cases hr' : DT.resolvePath pid' <;> simp only [hr'] at hmap <;>
          exact (congrArg Prod.fst hmap).trans he_eq
      subst hpid_eq; simp only [hres] at hmap; rw [← hmap]; rfl
  rw [hfg_s, hfg_f]
  -- Fast path: `first_G(s, P) ≠ first_G(f, P)`!
  by_cases hne_fg : Pe.firstReach Set.univ s ≠ Pe.firstReach Set.univ f
  · have hbne : (Pe.firstReach Set.univ s != Pe.firstReach Set.univ f) = true :=
      bne_iff_ne.mpr hne_fg
    simp only [hbne, ↓reduceIte]
    exact (DirectedPath.firstReach_avoid_eq_of_ne hne_fg).symm
  · push Not at hne_fg
    have hbeq : (Pe.firstReach Set.univ s != Pe.firstReach Set.univ f) = false :=
      Bool.eq_false_iff.mpr fun h ↦ bne_iff_ne.mp h hne_fg
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    cases hfs : Pe.firstReach Set.univ s with
    | none =>
      symm
      rw [DirectedPath.firstReach_eq_none_iff]
      intro i hi hri
      exact (DirectedPath.firstReach_eq_none_iff.mp hfs i hi) (hri.mono_set (Set.subset_univ _))
    | some y =>
      have hff : Pe.firstReach Set.univ f = some y := hne_fg.symm.trans hfs
      obtain ⟨hy_lt, hsy_univ, hsy_min⟩ := DirectedPath.firstReach_eq_some_iff.mp hfs
      -- Apply `selectHsf_spec` at `htf = []`!
      have hroot_s : [] ∈ DT.ancPieces s := DT.prefix_home_mem_ancPieces List.nil_prefix
      have hroot_f : [] ∈ DT.ancPieces f := DT.prefix_home_mem_ancPieces List.nil_prefix
      obtain ⟨hsf', b_s, hsel_eq, _, _, hhsf'_f, hnl', hhsf_s, hs_hsf, hf_nhsf, _, _, _⟩ :=
        DT.selectHsf_spec hf_exp hs_exp hroot_s hroot_f
      change (match selectHsf (DT.ancPiecesList s) (DT.ancPiecesList f) [] with
        | none => none | some (hsf', b_s) => _) = _
      rw [hsel_eq]
      dsimp only
      set hsf := hsf' ++ [b_s]
      have hhsf_all : hsf ∈ DT.allPieces := (DT.ancPieces_subset_allPieces hhsf_s).1
      -- Lookup `firstInPiece` for `(hsf, pid)`:
      have hloc_eq : ((cor41SLabel DT vid rev s).firstInPiece.find?
          fun e ↦ e.1 == hsf && e.2.1 == pid).bind (fun e ↦ e.2.2) =
          Pe.firstReach (DT.pieceVerts hsf : Set V) s := by
        have hmem : (hsf, pid, Pe.firstReach (DT.pieceVerts hsf : Set V) s) ∈
            (cor41SLabel DT vid rev s).firstInPiece := by
          simp only [cor41SLabel, List.mem_flatMap, List.mem_map]
          exact ⟨hsf, DT.mem_ancPieces_iff_mem_ancPiecesList.mp hhsf_s, pid, hpid_s,
            by simp [hres, Pe]⟩
        cases hf : (cor41SLabel DT vid rev s).firstInPiece.find?
            (fun e ↦ e.1 == hsf && e.2.1 == pid) with
        | none => have := List.find?_eq_none.mp hf _ hmem; simp at this
        | some e =>
          have he_mem := List.mem_of_find?_eq_some hf
          have he_pred := List.find?_some hf
          simp only [Bool.and_eq_true, beq_iff_eq] at he_pred
          simp only [cor41SLabel, List.mem_flatMap, List.mem_map] at he_mem
          obtain ⟨a', _, pid', _, hmap⟩ := he_mem
          have ha' : a' = hsf := by
            cases hr' : DT.resolvePath pid' <;> simp only [hr'] at hmap <;>
              exact (congrArg Prod.fst hmap).trans he_pred.1
          have hpid' : pid' = pid := by
            cases hr' : DT.resolvePath pid' <;> simp only [hr'] at hmap <;>
              exact (congrArg (fun x ↦ x.2.1) hmap).trans he_pred.2
          subst ha'; subst hpid'; simp only [hres] at hmap; rw [← hmap]; rfl
      rw [hloc_eq]
      -- Helper: any `FTReachable Ge s Pe[y] f` forces `Pe.firstReach ({f}ᶜ) s = some y`!
      have heq_y_of_ft : FTReachable Ge s (Pe.verts[y]'hy_lt) f →
          Pe.firstReach ({f}ᶜ : Set V) s = some y := fun hft ↦
        DirectedPath.firstReach_eq_some_iff.mpr ⟨hy_lt, ftReachable_iff.mp hft, fun j hj hrj ↦
          hsy_min j hj (hrj.mono_set (Set.subset_univ _))⟩
      -- Case: `s` already reaches `P[y]` inside `DT.pieceVerts hsf`!
      by_cases hloc_y : Pe.firstReach (DT.pieceVerts hsf : Set V) s = some y
      · simp only [hloc_y, beq_self_eq_true, ↓reduceIte]
        have hry_loc := (DirectedPath.firstReach_eq_some_iff.mp hloc_y).2.1
        have hft : FTReachable Ge s (Pe.verts[y]'hy_lt) f := by
          rw [ftReachable_iff]
          refine hry_loc.mono_set ?_
          intro x hx heq
          exact hf_nhsf (heq ▸ hx)
        exact (heq_y_of_ft hft).symm
      · have hloc_b : (Pe.firstReach (DT.pieceVerts hsf : Set V) s == some y) = false :=
          beq_false_of_ne hloc_y
        simp only [hloc_b, Bool.false_eq_true, ↓reduceIte]
        have hnot_loc_y : ¬ ReachableIn Ge (DT.pieceVerts hsf : Set V) s (Pe.verts[y]'hy_lt) := by
          intro hry
          apply hloc_y
          exact DirectedPath.firstReach_eq_some_iff.mpr ⟨hy_lt, hry, fun j hj hrj ↦
            hsy_min j hj (hrj.mono_set (Set.subset_univ _))⟩
        -- Exact lookup of `lf.pairEntries` for `(hsf, j, pid)`!
        have hfind_fpair : ∀ j, ∀ hj : j < (DT.bdrySubPaths hsf).length,
            ((cor41FLabel DT vid rev f).pairEntries.find? fun ef ↦
                ef.hsf == hsf && ef.psfIdx == j && ef.targetPid == pid) =
              let Psf := dirPath ((DT.bdrySubPaths hsf)[j]'hj).path rev
              let Spath := canonicalSuffixPath Ge Psf Pe y
              some ⟨hsf, j, pid, decide (f ∈ Spath), ftPrefixEndOf Ge Psf Pe y f,
                match maxSameFirst Ge Psf Pe y with
                | none => none
                | some u => if hu : u < Psf.verts.length then
                    Pe.firstReach ({f}ᶜ : Set V) (Psf.verts[u]'hu) else none⟩ := by
          intro j hj
          set Psf := dirPath ((DT.bdrySubPaths hsf)[j]'hj).path rev
          have hmem : (⟨hsf, j, pid,
              decide (f ∈ canonicalSuffixPath Ge Psf Pe y),
              ftPrefixEndOf Ge Psf Pe y f,
              match maxSameFirst Ge Psf Pe y with
              | none => none
              | some u => if hu : u < Psf.verts.length then
                  Pe.firstReach ({f}ᶜ : Set V) (Psf.verts[u]'hu)
                else none⟩ : Cor41FEntry) ∈ (cor41FLabel DT vid rev f).pairEntries := by
            simp only [cor41FLabel, List.mem_flatMap, List.mem_map, List.mem_cons,
              List.not_mem_nil, or_false, List.mem_finRange, true_and]
            refine ⟨hsf', DT.mem_ancPieces_iff_mem_ancPiecesList.mp hhsf'_f, b_s,
              by cases b_s <;> simp, ⟨j, hj⟩, pid, hpid_f, ?_⟩
            simp [hres, hff, hsf, Psf, Pe, Ge]
          cases hfk : (cor41FLabel DT vid rev f).pairEntries.find? (fun ef ↦
              ef.hsf == hsf && ef.psfIdx == j && ef.targetPid == pid) with
          | none => have := List.find?_eq_none.mp hfk _ hmem; simp at this
          | some ef =>
            have hef_mem := List.mem_of_find?_eq_some hfk
            have hef_pred := List.find?_some hfk
            simp only [Bool.and_eq_true, beq_iff_eq] at hef_pred
            simp only [cor41FLabel, List.mem_flatMap, List.mem_map, List.mem_cons,
              List.not_mem_nil, or_false, List.mem_finRange, true_and] at hef_mem
            obtain ⟨a', _, b', _, ⟨j', hj'⟩, pid', _, hmap⟩ := hef_mem
            have hhsf_eq : a' ++ [b'] = hsf := by
              cases hr' : DT.resolvePath pid' with
              | none =>
                simp only [hr'] at hmap; exact (congrArg Cor41FEntry.hsf hmap).trans hef_pred.1.1
              | some P' =>
                simp only [hr'] at hmap
                cases hfr' : (dirPath P' rev).firstReach Set.univ f <;> simp only [hfr'] at hmap <;>
                  exact (congrArg Cor41FEntry.hsf hmap).trans hef_pred.1.1
            have hj_eq : j' = j := by
              cases hr' : DT.resolvePath pid' with
              | none =>
                simp only [hr'] at hmap
                exact (congrArg Cor41FEntry.psfIdx hmap).trans hef_pred.1.2
              | some P' =>
                simp only [hr'] at hmap
                cases hfr' : (dirPath P' rev).firstReach Set.univ f <;> simp only [hfr'] at hmap <;>
                  exact (congrArg Cor41FEntry.psfIdx hmap).trans hef_pred.1.2
            have hpid_eq : pid' = pid := by
              cases hr' : DT.resolvePath pid' with
              | none =>
                simp only [hr'] at hmap
                exact (congrArg Cor41FEntry.targetPid hmap).trans hef_pred.2
              | some P' =>
                simp only [hr'] at hmap
                cases hfr' : (dirPath P' rev).firstReach Set.univ f <;> simp only [hfr'] at hmap <;>
                  exact (congrArg Cor41FEntry.targetPid hmap).trans hef_pred.2
            have ha'_eq : a' = hsf' := List.append_inj_left' hhsf_eq rfl
            have hb'_eq : b' = b_s := (List.cons.inj (List.append_inj_right' hhsf_eq rfl)).1
            cases ha'_eq; cases hb'_eq; cases hpid_eq; cases hj_eq
            have heq_entry : ef = ⟨hsf, j, pid,
                decide (f ∈ canonicalSuffixPath Ge Psf Pe y),
                ftPrefixEndOf Ge Psf Pe y f,
                match maxSameFirst Ge Psf Pe y with
                | none => none
                | some u => if hu : u < Psf.verts.length then
                    Pe.firstReach ({f}ᶜ : Set V) (Psf.verts[u]'hu)
                  else none⟩ := by
              rw [← hmap]
              simp [hres, hff, Psf, Pe, Ge, hsf]
            exact congrArg some heq_entry
        -- Characterize membership in `active`!
        let active := (cor41SLabel DT vid rev s).pairEntries.filter fun e ↦
          e.hsf == hsf && e.targetPid == pid && e.inI
        have hactive_mem : ∀ es, es ∈ active ↔
            ∃ (j : ℕ) (hj : j < (DT.bdrySubPaths hsf).length) (i0 : ℕ)
              (hi0 : i0 < (dirPath ((DT.bdrySubPaths hsf)[j]'hj).path rev).verts.length),
              let Psf := dirPath ((DT.bdrySubPaths hsf)[j]'hj).path rev
              Psf.firstReach (DT.pieceVerts hsf : Set V) s = some i0 ∧
              Pe.firstReach Set.univ (Psf.verts[i0]'hi0) = some y ∧
              es = ⟨hsf, j, pid, some i0, true,
                Pe.firstReach {w | w ∉ canonicalSuffixPath Ge Psf Pe y} s⟩ := by
          intro es
          simp only [active, List.mem_filter, Bool.and_eq_true, beq_iff_eq]
          constructor
          · rintro ⟨hes_mem, ⟨h1, h2⟩, h3⟩
            simp only [cor41SLabel, List.mem_flatMap, List.mem_finRange, true_and,
              List.mem_map] at hes_mem
            obtain ⟨hsf1, _, ⟨j, hj⟩, pid1, _, hmap⟩ := hes_mem
            have hhsf1 : hsf1 = hsf := by
              cases hr' : DT.resolvePath pid1 with
              | none => simp only [hr'] at hmap; exact (congrArg Cor41SEntry.hsf hmap).trans h1
              | some P' =>
                simp only [hr'] at hmap
                cases hfr' : (dirPath P' rev).firstReach Set.univ s <;> simp only [hfr'] at hmap <;>
                  exact (congrArg Cor41SEntry.hsf hmap).trans h1
            have hpid1 : pid1 = pid := by
              cases hr' : DT.resolvePath pid1 with
              | none =>
                simp only [hr'] at hmap; exact (congrArg Cor41SEntry.targetPid hmap).trans h2
              | some P' =>
                simp only [hr'] at hmap
                cases hfr' : (dirPath P' rev).firstReach Set.univ s <;> simp only [hfr'] at hmap <;>
                  exact (congrArg Cor41SEntry.targetPid hmap).trans h2
            subst hhsf1; subst hpid1
            simp only [hres] at hmap
            rw [show (dirPath P rev).firstReach Set.univ s = some y from hfs] at hmap
            rw [← hmap] at h3
            cases hi0_eq :
                (dirPath ((DT.bdrySubPaths hsf)[j]'hj).path rev).firstReach
                  (DT.pieceVerts hsf : Set V) s with
            | none => simp [hi0_eq] at h3
            | some i0 =>
              simp only [hi0_eq] at h3
              split_ifs at h3 with hi0_lt
              have hfi0 := of_decide_eq_true h3
              refine ⟨j, hj, i0, hi0_lt, hi0_eq, hfi0, ?_⟩
              rw [← hmap]; simp [hi0_eq, hi0_lt, hfi0, Pe, Ge]
          · rintro ⟨j, hj, i0, hi0, hloc_j, hfi0, rfl⟩
            refine ⟨?_, ⟨rfl, rfl⟩, rfl⟩
            simp only [cor41SLabel, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
            refine ⟨hsf, DT.mem_ancPieces_iff_mem_ancPiecesList.mp hhsf_s, ⟨j, hj⟩, pid, hpid_s,
              ?_⟩
            simp [hres, hfs, hloc_j, hi0, hfi0, Pe, Ge]
        -- Helper: any vertex `w ∈ DT.bdry hsf` reachable from `s` in `DT.pieceVerts hsf` that can
        -- reach `P[y]` in `G` yields an entry in `active` (and if `w ⇝ P[y]` avoids `f`, it also
        -- satisfies `FTReachable Ge Psf[i0] P[y] f`)!
        have hex_active_of_bdry : ∀ w ∈ DT.bdry hsf,
            ReachableIn Ge (DT.pieceVerts hsf : Set V) s w →
            ReachableIn Ge Set.univ w (Pe.verts[y]'hy_lt) →
            ∃ (j : ℕ) (hj : j < (DT.bdrySubPaths hsf).length) (i0 : ℕ)
              (hi0 : i0 < (dirPath ((DT.bdrySubPaths hsf)[j]'hj).path rev).verts.length),
              let Psf := dirPath ((DT.bdrySubPaths hsf)[j]'hj).path rev
              Psf.firstReach (DT.pieceVerts hsf : Set V) s = some i0 ∧
              Pe.firstReach Set.univ (Psf.verts[i0]'hi0) = some y ∧
              (FTReachable Ge w (Pe.verts[y]'hy_lt) f →
                FTReachable Ge (Psf.verts[i0]'hi0) (Pe.verts[y]'hy_lt) f) := by
          intro w hw_b hsw hwy
          obtain ⟨eb, heb, hw_eb⟩ := (DT.mem_bdry_iff_exists_bdrySubPaths hhsf_all w).mp hw_b
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem heb
          obtain ⟨iw, hiw, hw_eq⟩ := List.getElem_of_mem (mem_dirPath_verts.mpr hw_eb)
          set Psf := dirPath ((DT.bdrySubPaths hsf)[j]'hj).path rev
          cases hloc_j : Psf.firstReach (DT.pieceVerts hsf : Set V) s with
          | none =>
            exact ((DirectedPath.firstReach_eq_none_iff.mp hloc_j) iw hiw (hw_eq ▸ hsw)).elim
          | some i0 =>
            obtain ⟨hi0, hsi0, hmin0⟩ := DirectedPath.firstReach_eq_some_iff.mp hloc_j
            have hi0_le : i0 ≤ iw := hmin0 iw hiw (hw_eq ▸ hsw)
            have hPsf_sub : ∀ x ∈ Psf.verts, x ∈ DT.pieceVerts hsf := fun x hx ↦
              (DT.mem_bdry_iff.mp
                (((DT.bdrySubPaths hsf)[j]'hj).subset_bdry x (mem_dirPath_verts.mp hx))).1
            have hi0_w_ft : FTReachable Ge (Psf.verts[i0]'hi0) w f := by
              rw [← hw_eq, ftReachable_iff]
              exact Psf.reachableIn_of_le hi0_le hiw fun m hm _ _ heq ↦
                hf_nhsf (heq ▸ hPsf_sub _ (List.getElem_mem hm))
            have hi0_y : ReachableIn Ge Set.univ (Psf.verts[i0]'hi0) (Pe.verts[y]'hy_lt) :=
              ((ftReachable_iff.mp hi0_w_ft).mono_set (Set.subset_univ _)).trans hwy
            have hfi0 : Pe.firstReach Set.univ (Psf.verts[i0]'hi0) = some y :=
              DirectedPath.firstReach_eq_some_iff.mpr ⟨hy_lt, hi0_y, fun q hq hrq ↦
                hsy_min q hq ((hsi0.mono_set (Set.subset_univ _)).trans hrq)⟩
            exact ⟨j, hj, i0, hi0, hloc_j, hfi0, fun hft_w ↦
              ftReachable_iff.mpr ((ftReachable_iff.mp hi0_w_ft).trans (ftReachable_iff.mp hft_w))⟩
        -- Show `active` is NONEMPTY (from `hsy_univ` and `hnot_loc_y`)!
        have hactive_ne : active ≠ [] := by
          obtain ⟨w, hw_b, hsw, hwy⟩ :=
            exists_bdry_split_of_not_reachableIn_pieceVerts DT hhsf_all rev
            (W := Set.univ) hs_hsf hsy_univ (by simpa [Set.univ_inter] using hnot_loc_y)
          obtain ⟨j, hj, i0, hi0, hloc_j, hfi0, _⟩ := hex_active_of_bdry w hw_b
            (by simpa [Set.univ_inter] using hsw) hwy
          intro hnil
          have hmem := (hactive_mem _).mpr ⟨j, hj, i0, hi0, hloc_j, hfi0, rfl⟩
          rw [hnil] at hmem; simp at hmem
        -- Analyze `certY`!
        let certY := active.any fun es ↦
          match (cor41FLabel DT vid rev f).pairEntries.find? fun ef ↦
              ef.hsf == hsf && ef.psfIdx == es.psfIdx && ef.targetPid == pid with
          | none => false
          | some ef => !ef.fOnS || optLeBool es.firstInHsf ef.ftPrefixEnd
        by_cases hcert : certY = true
        · -- Case 1: certified `FTReachable Ge s Pe[y] f`, returning `some y`!
          change (if certY then some y else _) = _
          simp only [hcert, ↓reduceIte]
          simp only [certY, List.any_eq_true] at hcert
          obtain ⟨es, hes_act, hes_ok⟩ := hcert
          obtain ⟨j, hj, i0, hi0, hloc_j, hfi0, rfl⟩ := (hactive_mem es).mp hes_act
          set Psf := dirPath ((DT.bdrySubPaths hsf)[j]'hj).path rev
          rw [hfind_fpair j hj] at hes_ok
          simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hes_ok
          have hPsf_sub : ∀ x ∈ Psf.verts, x ∈ DT.pieceVerts hsf := fun x hx ↦
            (DT.mem_bdry_iff.mp
              (((DT.bdrySubPaths hsf)[j]'hj).subset_bdry x (mem_dirPath_verts.mp hx))).1
          have hsi0_ft : FTReachable Ge s (Psf.verts[i0]'hi0) f := by
            rw [ftReachable_iff]
            refine (DirectedPath.firstReach_eq_some_iff.mp hloc_j).2.1.mono_set ?_
            intro x hx heq
            exact hf_nhsf (heq ▸ hx)
          have hft_y : FTReachable Ge s (Pe.verts[y]'hy_lt) f := by
            rcases hes_ok with hf_notS | hopt_pref
            · -- `f ∉ S_path`: `s ⇝ Psf[i0] ⇝ Psf[u] ⇝ P[y]` avoids `f`!
              have hne_I : (sameFirstInterval Ge Psf Pe y).Nonempty :=
                ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi0, hi0, hfi0⟩⟩
              set u := (sameFirstInterval Ge Psf Pe y).max' hne_I
              have hmax_u : maxSameFirst Ge Psf Pe y = some u := by
                simp [maxSameFirst, hne_I, u]
              obtain ⟨hu_lt, _, hmax_le⟩ := maxSameFirst_eq_some_iff.mp hmax_u
              have hi0_u : i0 ≤ u := hmax_le i0 hi0 hfi0
              have hi0_u_ft : FTReachable Ge (Psf.verts[i0]'hi0) (Psf.verts[u]'hu_lt) f :=
                ftReachable_iff.mpr (Psf.reachableIn_of_le hi0_u hu_lt fun m hm _ _ heq ↦
                  hf_nhsf (heq ▸ hPsf_sub _ (List.getElem_mem hm)))
              obtain ⟨_, hSch, hSh, hSl⟩ := canonicalSuffixPath_spec hmax_u hy_lt
              have hu_y_ft : FTReachable Ge (Psf.verts[u]'hu_lt) (Pe.verts[y]'hy_lt) f := by
                rw [ftReachable_iff, reachableIn_iff_exists_list]
                exact ⟨canonicalSuffixPath Ge Psf Pe y, hSch, hSh, hSl, fun x hx heq ↦
                  hf_notS (heq ▸ hx)⟩
              exact ftReachable_iff.mpr
                (((ftReachable_iff.mp hsi0_ft).trans (ftReachable_iff.mp hi0_u_ft)).trans
                  (ftReachable_iff.mp hu_y_ft))
            · -- `i0 ≤ ftPrefixEnd`: `s ⇝ Psf[i0] ⇝ Psf[j*] ⇝ P[y]` avoids `f`!
              change optLeBool (some i0) (ftPrefixEndOf Ge Psf Pe y f) = true at hopt_pref
              cases hpref : ftPrefixEndOf Ge Psf Pe y f with
              | none => simp [hpref, optLeBool_none_right] at hopt_pref
              | some jstar =>
                simp only [hpref, optLeBool_some_some, decide_eq_true_eq] at hopt_pref
                simp only [ftPrefixEndOf, hy_lt, ↓reduceDIte] at hpref
                split_ifs at hpref with hne_g
                have hjstar_eq := Option.some.inj hpref
                have hmem_g := Finset.mem_filter.mp (hjstar_eq ▸ Finset.max'_mem _ hne_g)
                obtain ⟨hjstar_lt, hft_jstar⟩ := hmem_g.2
                have hi0_jstar_ft : FTReachable Ge (Psf.verts[i0]'hi0)
                    (Psf.verts[jstar]'hjstar_lt) f :=
                  ftReachable_iff.mpr (Psf.reachableIn_of_le hopt_pref hjstar_lt fun m hm _ _ heq ↦
                    hf_nhsf (heq ▸ hPsf_sub _ (List.getElem_mem hm)))
                exact ftReachable_iff.mpr
                  (((ftReachable_iff.mp hsi0_ft).trans (ftReachable_iff.mp hi0_jstar_ft)).trans
                    (ftReachable_iff.mp hft_jstar))
          exact (heq_y_of_ft hft_y).symm
        · -- Case 2: `certY = false`, pick `es :: _` from `active`!
          have hcertf : certY = false := Bool.eq_false_iff.mpr hcert
          change (if certY then some y else _) = _
          simp only [hcertf, Bool.false_eq_true, ↓reduceIte]
          change (match active with
            | [] => none
            | es :: _ =>
              let candB := match (cor41FLabel DT vid rev f).pairEntries.find?
                  fun (ef : Cor41FEntry) ↦
                    ef.hsf == hsf && ef.psfIdx == es.psfIdx && ef.targetPid == pid with
                | none => none
                | some ef => ef.firstFromU
              optMin es.firstAvoidS candB) = _
          cases hact : active with
          | nil => exact (hactive_ne hact).elim
          | cons es rest =>
            have hes_act : es ∈ active := by rw [hact]; exact List.mem_cons_self ..
            obtain ⟨j0, hj0, i0, hi0, hloc_j0, hfi0, rfl⟩ := (hactive_mem es).mp hes_act
            set Psf0 := dirPath ((DT.bdrySubPaths hsf)[j0]'hj0).path rev
            set Spath0 := canonicalSuffixPath Ge Psf0 Pe y
            have hPsf0_sub : ∀ x ∈ Psf0.verts, x ∈ DT.pieceVerts hsf := fun x hx ↦
              (DT.mem_bdry_iff.mp
                (((DT.bdrySubPaths hsf)[j0]'hj0).subset_bdry x (mem_dirPath_verts.mp hx))).1
            have hne_I0 : (sameFirstInterval Ge Psf0 Pe y).Nonempty :=
              ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi0, hi0, hfi0⟩⟩
            set u0 := (sameFirstInterval Ge Psf0 Pe y).max' hne_I0
            have hmax_u0 : maxSameFirst Ge Psf0 Pe y = some u0 := by
              simp [maxSameFirst, hne_I0, u0]
            obtain ⟨hu0_lt, _, hmax_le0⟩ := maxSameFirst_eq_some_iff.mp hmax_u0
            have hi0_u0 : i0 ≤ u0 := hmax_le0 i0 hi0 hfi0
            -- From `certY = false` applied to `es`: `f ∈ Spath0`!
            have hf_on_S0 : f ∈ Spath0 := by
              have hnot_ok := List.any_eq_false.mp hcertf _ hes_act
              rw [hfind_fpair j0 hj0] at hnot_ok
              simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
                not_or, not_not] at hnot_ok
              exact hnot_ok.1
            -- Also from `certY = false`: `¬ FTReachable Ge s Pe[y] f`!
            have hnot_ft_y : ¬ FTReachable Ge s (Pe.verts[y]'hy_lt) f := by
              intro hft_y
              have hnot_loc' : ¬ ReachableIn Ge (({f}ᶜ : Set V) ∩ (DT.pieceVerts hsf : Set V))
                  s (Pe.verts[y]'hy_lt) := fun h ↦
                hnot_loc_y (h.mono_set Set.inter_subset_right)
              obtain ⟨w, hw_b, hsw, hwy_ft⟩ := exists_bdry_split_of_not_reachableIn_pieceVerts DT
                hhsf_all rev (W := ({f}ᶜ : Set V)) hs_hsf (ftReachable_iff.mp hft_y) hnot_loc'
              obtain ⟨j1, hj1, i1, hi1, hloc_j1, hfi1, himp_ft⟩ := hex_active_of_bdry w hw_b
                (hsw.mono_set Set.inter_subset_right) (hwy_ft.mono_set (Set.subset_univ _))
              set Psf1 := dirPath ((DT.bdrySubPaths hsf)[j1]'hj1).path rev
              have hft_i1 : FTReachable Ge (Psf1.verts[i1]'hi1)
                  (Pe.verts[y]'hy_lt) f := himp_ft (ftReachable_iff.mpr hwy_ft)
              have hes1_act := (hactive_mem _).mpr ⟨j1, hj1, i1, hi1, hloc_j1, hfi1, rfl⟩
              have hnot_ok1 := List.any_eq_false.mp hcertf _ hes1_act
              rw [hfind_fpair j1 hj1] at hnot_ok1
              simp only [Bool.or_eq_true, not_or] at hnot_ok1
              -- Yet `i1 ≤ ftPrefixEndOf`, contradicting `hnot_ok1.2`!
              let good1 := (sameFirstInterval Ge Psf1 Pe y).filter fun m ↦
                ∃ hm : m < Psf1.verts.length,
                  FTReachable Ge (Psf1.verts[m]'hm) (Pe.verts[y]'hy_lt) f
              have hi1_g : i1 ∈ good1 := Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi1, hi1, hfi1⟩, hi1, hft_i1⟩
              have hne_g1 : good1.Nonempty := ⟨i1, hi1_g⟩
              have hpref_eq : ftPrefixEndOf Ge Psf1 Pe y f = some (good1.max' hne_g1) := by
                simp [ftPrefixEndOf, hy_lt, good1, hne_g1]
              have hle_g1 : i1 ≤ good1.max' hne_g1 := Finset.le_max' good1 i1 hi1_g
              have hopt_t : optLeBool (some i1) (ftPrefixEndOf Ge Psf1 Pe y f) = true := by
                rw [hpref_eq, optLeBool_some_some, decide_eq_true_eq]; exact hle_g1
              exact hnot_ok1.2 hopt_t
            -- Evaluate the returned value:
            -- `optMin (Pe.firstReach {w | w ∉ Spath0} s) (Pe.firstReach {f}ᶜ Psf0[u0])`
            dsimp only
            rw [hfind_fpair j0 hj0]
            change optMin (Pe.firstReach {w | w ∉ Spath0} s)
              (match maxSameFirst Ge Psf0 Pe y with
              | none => none
              | some u => if hu : u < Psf0.verts.length then
                  Pe.firstReach ({f}ᶜ : Set V) (Psf0.verts[u]'hu) else none) = _
            rw [hmax_u0]
            simp only [hu0_lt, ↓reduceDIte]
            set cA := Pe.firstReach {w | w ∉ Spath0} s
            set cB := Pe.firstReach ({f}ᶜ : Set V) (Psf0.verts[u0]'hu0_lt)
            have hsu0_ft : FTReachable Ge s (Psf0.verts[u0]'hu0_lt) f := by
              have h1 : ReachableIn Ge ({f}ᶜ : Set V) s (Psf0.verts[i0]'hi0) := by
                refine (DirectedPath.firstReach_eq_some_iff.mp hloc_j0).2.1.mono_set ?_
                intro x hx heq
                exact hf_nhsf (heq ▸ hx)
              have h2 :
                  ReachableIn Ge ({f}ᶜ : Set V) (Psf0.verts[i0]'hi0) (Psf0.verts[u0]'hu0_lt) :=
                Psf0.reachableIn_of_le hi0_u0 hu0_lt fun m hm _ _ heq ↦
                  hf_nhsf (heq ▸ hPsf0_sub _ (List.getElem_mem hm))
              exact ftReachable_iff.mpr (h1.trans h2)
            -- Soundness: `optMin cA cB = some q ⟹ FTReachable Ge s Pe[q] f`
            have hsound : ∀ q, optMin cA cB = some q →
                ∃ hq : q < Pe.verts.length, FTReachable Ge s (Pe.verts[q]'hq) f := by
              intro q hq_eq
              have hor : cA = some q ∨ cB = some q := by
                cases hcA : cA with
                | none =>
                  rw [hcA, optMin_none_left] at hq_eq; exact Or.inr hq_eq
                | some qa =>
                  cases hcB : cB with
                  | none =>
                    rw [hcA, hcB, optMin_none_right] at hq_eq; exact Or.inl hq_eq
                  | some qb =>
                    rw [hcA, hcB, optMin_some_some] at hq_eq
                    have hmin := Option.some.inj hq_eq
                    rcases min_choice qa qb with hm | hm
                    · exact Or.inl (congrArg some (hm.symm.trans hmin))
                    · exact Or.inr (congrArg some (hm.symm.trans hmin))
              rcases hor with hA | hB
              · obtain ⟨hq, hrA, _⟩ := DirectedPath.firstReach_eq_some_iff.mp hA
                refine ⟨hq, ?_⟩
                rw [ftReachable_iff]
                refine hrA.mono_set ?_
                intro x hx heq
                exact hx (heq ▸ hf_on_S0)
              · obtain ⟨hq, hrB, _⟩ := DirectedPath.firstReach_eq_some_iff.mp hB
                exact ⟨hq, ftReachable_iff.mpr ((ftReachable_iff.mp hsu0_ft).trans hrB)⟩
            -- Completeness: `FTReachable Ge s Pe[q] f ⟹ ∃ q', optMin cA cB = some q' ∧ q' ≤ q`
            have hcomp : ∀ q, ∀ hq : q < Pe.verts.length, FTReachable Ge s (Pe.verts[q]'hq) f →
                ∃ q', optMin cA cB = some q' ∧ q' ≤ q := by
              intro q hq hft_q
              obtain ⟨l, hch, hh, hl, hS⟩ :=
                reachableIn_iff_exists_list.mp (ftReachable_iff.mp hft_q)
              by_cases hinter : ∃ z ∈ l, z ∈ Spath0
              · -- `l` meets `Spath0` at `z ≠ f`!
                obtain ⟨z, hz_l, hz_S0⟩ := hinter
                have hzf : z ≠ f := hS z hz_l
                obtain ⟨hSnd, hSch, hSh, hSl⟩ := canonicalSuffixPath_spec hmax_u0 hy_lt
                obtain ⟨k, hk, hzk⟩ := List.getElem_of_mem hz_l
                have hsz_ft : FTReachable Ge s z f := by
                  rw [ftReachable_iff, reachableIn_iff_exists_list]
                  have hlen_t : (l.take (k + 1)).length = k + 1 := by
                    rw [List.length_take, Nat.min_eq_left (by omega)]
                  refine ⟨l.take (k + 1), ?_, ?_, ?_, fun x hx ↦ hS x (List.mem_of_mem_take hx)⟩
                  · rw [List.isChain_iff_getElem] at hch ⊢
                    intro m hm; rw [hlen_t] at hm; simp only [List.getElem_take]
                    exact hch m (by omega)
                  · rw [List.head?_take, ite_eq_right_iff.mpr (fun _ ↦ by omega), hh]
                  · rw [List.getLast?_eq_getElem?, hlen_t, Nat.add_sub_cancel,
                      List.getElem?_eq_getElem (by omega : k < (l.take (k + 1)).length),
                      List.getElem_take, hzk]
                have hzq_ft : FTReachable Ge z (Pe.verts[q]'hq) f := by
                  rw [ftReachable_iff, reachableIn_iff_exists_list]
                  refine ⟨l.drop k, ?_, ?_, ?_, fun x hx ↦ hS x (List.mem_of_mem_drop hx)⟩
                  · rw [List.isChain_iff_getElem] at hch ⊢
                    intro m hm; simp only [List.length_drop] at hm; simp only [List.getElem_drop]
                    simpa [Nat.add_assoc] using hch (k + m) (by omega)
                  · rw [List.head?_drop, List.getElem?_eq_getElem hk, hzk]
                  · rw [List.getLast?_drop, ite_eq_right_iff.mpr (fun _ ↦ by omega), hl]
                rcases split_nodup_chain_at_fault hSnd hSch hSh hSl hz_S0 hf_on_S0 hzf with
                  hu0_z | hz_y
                · have hu0_q : ReachableIn Ge ({f}ᶜ : Set V) (Psf0.verts[u0]'hu0_lt)
                      (Pe.verts[q]'hq) :=
                    (ftReachable_iff.mp hu0_z).trans (ftReachable_iff.mp hzq_ft)
                  cases hcB : cB with
                  | none =>
                    exact ((DirectedPath.firstReach_eq_none_iff.mp hcB) q hq hu0_q).elim
                  | some qb =>
                    have hle := (DirectedPath.firstReach_eq_some_iff.mp hcB).2.2 q hq hu0_q
                    cases hcA : cA with
                    | none => exact ⟨qb, optMin_none_left _, hle⟩
                    | some qa => exact ⟨min qa qb, optMin_some_some qa qb,
                      le_trans (min_le_right _ _) hle⟩
                · exact (hnot_ft_y (ftReachable_iff.mpr
                    ((ftReachable_iff.mp hsz_ft).trans (ftReachable_iff.mp hz_y)))).elim
              · -- `l` is completely disjoint from `Spath0`!
                push Not at hinter
                have hdisj : ReachableIn Ge {w | w ∉ Spath0} s (Pe.verts[q]'hq) :=
                  reachableIn_iff_exists_list.mpr ⟨l, hch, hh, hl, hinter⟩
                cases hcA : cA with
                | none =>
                  exact ((DirectedPath.firstReach_eq_none_iff.mp hcA) q hq hdisj).elim
                | some qa =>
                  have hle := (DirectedPath.firstReach_eq_some_iff.mp hcA).2.2 q hq hdisj
                  cases hcB : cB with
                  | none => exact ⟨qa, optMin_none_right _, hle⟩
                  | some qb => exact ⟨min qa qb, optMin_some_some qa qb,
                    le_trans (min_le_left _ _) hle⟩
            -- Combine soundness + completeness to conclude `optMin cA cB = Pe.firstReach ({f}ᶜ) s`!
            cases hres_opt : optMin cA cB with
            | none =>
              symm; rw [DirectedPath.firstReach_eq_none_iff]
              intro q hq hrq
              obtain ⟨q', hq', _⟩ := hcomp q hq (ftReachable_iff.mpr hrq)
              rw [hres_opt] at hq'; simp at hq'
            | some q =>
              symm; rw [DirectedPath.firstReach_eq_some_iff]
              obtain ⟨hq, hrq⟩ := hsound q hres_opt
              refine ⟨hq, ftReachable_iff.mp hrq, fun j hj hrj ↦ ?_⟩
              obtain ⟨q', hq', hle⟩ := hcomp j hj (ftReachable_iff.mpr hrj)
              rw [hres_opt] at hq'; exact (Option.some.inj hq') ▸ hle

/-- Explicit polynomial length and value bounds on `cor41SLabel` and `cor41FLabel`. -/
lemma cor41Label_bounds [Fintype V] (DT : DecompTree Tri T Finset.univ)
    (vid : V ≃ Fin (Fintype.card V)) (rev : Bool) (v : V) :
    let D := DT.depth
    let N := Fintype.card V
    let ls := cor41SLabel DT vid rev v
    let lf := cor41FLabel DT vid rev v
    (ls.vertId ≤ N ∧ ls.ancPieces.length ≤ 2 * (D + 1) ∧ (∀ p ∈ ls.ancPieces, p.length ≤ D) ∧
     ls.firstGlobal.length ≤ 200 * (D + 2) ^ 4 ∧
     (∀ e ∈ ls.firstGlobal, e.1.piece.length ≤ D + 1 ∧ e.1.idx ≤ 30 * (D + 2) ^ 3 ∧
       ∀ a, e.2 = some a → a ≤ N) ∧
     ls.firstInPiece.length ≤ 400 * (D + 2) ^ 5 ∧
     (∀ e ∈ ls.firstInPiece, e.1.length ≤ D ∧ e.2.1.piece.length ≤ D + 1 ∧
       e.2.1.idx ≤ 30 * (D + 2) ^ 3 ∧ ∀ a, e.2.2 = some a → a ≤ N) ∧
     ls.explicit.length ≤ 2500 * (D + 2) ^ 6 ∧
     (∀ e ∈ ls.explicit, e.1 ≤ N ∧ e.2.1.piece.length ≤ D + 1 ∧ e.2.1.idx ≤ 30 * (D + 2) ^ 3 ∧
       ∀ a, e.2.2 = some a → a ≤ N) ∧
     ls.pairEntries.length ≤ 12000 * (D + 2) ^ 8 ∧
     (∀ e ∈ ls.pairEntries, e.hsf.length ≤ D ∧ e.psfIdx ≤ 30 * (D + 2) ^ 3 ∧
       e.targetPid.piece.length ≤ D + 1 ∧ e.targetPid.idx ≤ 30 * (D + 2) ^ 3 ∧
       (∀ a, e.firstInHsf = some a → a ≤ N) ∧ (∀ a, e.firstAvoidS = some a → a ≤ N))) ∧
    (lf.vertId ≤ N ∧ lf.ancPieces.length ≤ 2 * (D + 1) ∧ (∀ p ∈ lf.ancPieces, p.length ≤ D) ∧
     lf.firstGlobal.length ≤ 200 * (D + 2) ^ 4 ∧
     (∀ e ∈ lf.firstGlobal, e.1.piece.length ≤ D + 1 ∧ e.1.idx ≤ 30 * (D + 2) ^ 3 ∧
       ∀ a, e.2 = some a → a ≤ N) ∧
     lf.explicit.length ≤ 2500 * (D + 2) ^ 6 ∧
     (∀ e ∈ lf.explicit, e.1 ≤ N ∧ e.2.1.piece.length ≤ D + 1 ∧ e.2.1.idx ≤ 30 * (D + 2) ^ 3 ∧
       ∀ a, e.2.2 = some a → a ≤ N) ∧
     lf.pairEntries.length ≤ 24000 * (D + 2) ^ 8 ∧
     (∀ e ∈ lf.pairEntries, e.hsf.length ≤ D + 1 ∧ e.psfIdx ≤ 30 * (D + 2) ^ 3 ∧
       e.targetPid.piece.length ≤ D + 1 ∧ e.targetPid.idx ≤ 30 * (D + 2) ^ 3 ∧
       (∀ a, e.ftPrefixEnd = some a → a ≤ N) ∧ (∀ a, e.firstFromU = some a → a ≤ N))) := by
  classical
  set D := DT.depth
  have hbdry : ∀ a, (DT.bdrySubPaths a).length ≤ 30 * (D + 2) ^ 3 := fun a ↦ by
    have h := DT.length_bdrySubPaths_le a; nlinarith [sq_nonneg D]
  have hrel_len : (DT.relevantPathIds v).length ≤ 200 * (D + 2) ^ 4 := by
    have h := DT.length_relevantPathIds_le v; nlinarith [sq_nonneg D, sq_nonneg (D + 2)]
  have hexp_len : (DT.explicitPeers v).toList.length ≤ 12 * (D + 2) ^ 2 := by
    rw [Finset.length_toList]; have h := DT.card_explicitPeers_le v; nlinarith [sq_nonneg D]
  have hanc_len : (DT.ancPiecesList v).length ≤ 2 * (D + 2) :=
    le_trans (DT.length_ancPiecesList_le v) (by omega)
  have hpid_b : ∀ pid ∈ DT.relevantPathIds v,
      pid.piece.length ≤ D + 1 ∧ pid.idx ≤ 30 * (D + 2) ^ 3 := by
    intro pid hp
    simp only [DecompTree.relevantPathIds, List.mem_dedup, List.mem_flatMap,
      DecompTree.piecePathIds,
      List.mem_append, List.mem_map, List.mem_range] at hp
    obtain ⟨a, ha, h⟩ := hp
    have ha_le : a.length ≤ D := DT.length_le_depth_of_mem_ancPiecesList ha
    rcases h with ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
    · have h1 := DT.length_sepPaths_le a
      exact ⟨by simp [PathId.piece]; omega, by simp [PathId.idx]; nlinarith [sq_nonneg D]⟩
    · have h1 := hbdry a; exact ⟨by simp [PathId.piece]; omega, by simp [PathId.idx]; omega⟩
    · have h1 := hbdry (a ++ [true])
      exact ⟨by simp [PathId.piece]; omega, by simp [PathId.idx]; omega⟩
    · have h1 := hbdry (a ++ [false])
      exact ⟨by simp [PathId.piece]; omega, by simp [PathId.idx]; omega⟩
  have hfr_le : ∀ {P : DirectedPath G} {W : Set V} {u a : V} {k : ℕ},
      (dirPath P rev).firstReach W u = some k → k ≤ Fintype.card V := by
    intro P W u _ k hk
    have h1 := (DirectedPath.firstReach_eq_some_iff.mp hk).1
    rw [length_dirPath_verts] at h1
    exact le_trans (le_of_lt h1) P.nodup.length_le_card
  have hftp_le : ∀ {Psf Pe : DirectedPath (dirDigraph G rev)} {y k : ℕ},
      ftPrefixEndOf (dirDigraph G rev) Psf Pe y v = some k → k ≤ Fintype.card V := by
    intro Psf Pe y k hk
    simp only [ftPrefixEndOf] at hk; split_ifs at hk with hy hne
    have hm := Finset.mem_filter.mp ((Option.some.inj hk) ▸ Finset.max'_mem _ hne)
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hm.1).1
    exact le_trans (le_of_lt hlt) Psf.nodup.length_le_card
  refine ⟨⟨le_of_lt (vid v).isLt, DT.length_ancPiecesList_le v,
    fun _ hp ↦ DT.length_le_depth_of_mem_ancPiecesList hp,
    by simpa [cor41SLabel] using hrel_len, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨le_of_lt (vid v).isLt, DT.length_ancPiecesList_le v,
    fun _ hp ↦ DT.length_le_depth_of_mem_ancPiecesList hp,
    by simpa [cor41FLabel] using hrel_len, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro e he; simp only [cor41SLabel, List.mem_map] at he; obtain ⟨pid, hp, rfl⟩ := he
    cases DT.resolvePath pid with
    | none => exact ⟨(hpid_b pid hp).1, (hpid_b pid hp).2, by simp⟩
    | some P => exact ⟨(hpid_b pid hp).1, (hpid_b pid hp).2, fun _ hk ↦ hfr_le (a := v) hk⟩
  · calc (cor41SLabel DT vid rev v).firstInPiece.length
        ≤ (DT.ancPiecesList v).length * (200 * (D + 2) ^ 4) :=
          length_flatMap_le_mul _ _ fun _ _ ↦ by simpa using hrel_len
      _ ≤ 2 * (D + 2) * (200 * (D + 2) ^ 4) := Nat.mul_le_mul_right _ hanc_len
      _ = 400 * (D + 2) ^ 5 := by ring
  · intro e he; simp only [cor41SLabel, List.mem_flatMap, List.mem_map] at he
    obtain ⟨a, ha, pid, hp, rfl⟩ := he
    cases DT.resolvePath pid with
    | none => exact ⟨DT.length_le_depth_of_mem_ancPiecesList ha, (hpid_b pid hp).1,
        (hpid_b pid hp).2, by simp⟩
    | some P => exact ⟨DT.length_le_depth_of_mem_ancPiecesList ha, (hpid_b pid hp).1,
        (hpid_b pid hp).2, fun _ hk ↦ hfr_le (a := v) hk⟩
  · calc (cor41SLabel DT vid rev v).explicit.length
        ≤ (DT.explicitPeers v).toList.length * (200 * (D + 2) ^ 4) :=
          length_flatMap_le_mul _ _ fun _ _ ↦ by simpa using hrel_len
      _ ≤ 12 * (D + 2) ^ 2 * (200 * (D + 2) ^ 4) := Nat.mul_le_mul_right _ hexp_len
      _ ≤ 2500 * (D + 2) ^ 6 := by nlinarith [pow_nonneg (Nat.zero_le (D + 2)) 6]
  · intro e he; simp only [cor41SLabel, List.mem_flatMap, List.mem_map] at he
    obtain ⟨f, _, pid, hp, rfl⟩ := he
    cases DT.resolvePath pid with
    | none => exact ⟨le_of_lt (vid f).isLt, (hpid_b pid hp).1, (hpid_b pid hp).2, by simp⟩
    | some P => exact ⟨le_of_lt (vid f).isLt, (hpid_b pid hp).1, (hpid_b pid hp).2,
        fun _ hk ↦ hfr_le (a := v) hk⟩
  · calc (cor41SLabel DT vid rev v).pairEntries.length
        ≤ (DT.ancPiecesList v).length * (30 * (D + 2) ^ 3 * (200 * (D + 2) ^ 4)) :=
          length_flatMap_le_mul _ _ fun a _ ↦
            le_trans (length_flatMap_le_mul _ _ fun _ _ ↦ by simpa using hrel_len)
              (by rw [List.length_finRange]; exact Nat.mul_le_mul_right _ (hbdry a))
      _ ≤ 2 * (D + 2) * (30 * (D + 2) ^ 3 * (200 * (D + 2) ^ 4)) := Nat.mul_le_mul_right _ hanc_len
      _ = 12000 * (D + 2) ^ 8 := by ring
  · intro e he; simp only [cor41SLabel, List.mem_flatMap, List.mem_map, List.mem_finRange,
      true_and] at he
    obtain ⟨hsf, hhsf, ⟨j, hj⟩, pid, hp, rfl⟩ := he
    have hj_le := le_trans (le_of_lt hj) (hbdry hsf)
    have hPsf_le : ∀ a, (dirPath ((DT.bdrySubPaths hsf)[j]'hj).path rev).firstReach
        (DT.pieceVerts hsf : Set V) v = some a → a ≤ Fintype.card V := fun _ hk ↦ hfr_le (a := v) hk
    cases hr : DT.resolvePath pid with
    | none => exact ⟨DT.length_le_depth_of_mem_ancPiecesList hhsf, hj_le, (hpid_b pid hp).1,
        (hpid_b pid hp).2, hPsf_le, by simp⟩
    | some P =>
      dsimp only
      cases hfg : (dirPath P rev).firstReach Set.univ v with
      | none => exact ⟨DT.length_le_depth_of_mem_ancPiecesList hhsf, hj_le, (hpid_b pid hp).1,
          (hpid_b pid hp).2, hPsf_le, by simp⟩
      | some y => exact ⟨DT.length_le_depth_of_mem_ancPiecesList hhsf, hj_le, (hpid_b pid hp).1,
          (hpid_b pid hp).2, hPsf_le, fun _ hk ↦ hfr_le (a := v) hk⟩
  · intro e he; simp only [cor41FLabel, List.mem_map] at he; obtain ⟨pid, hp, rfl⟩ := he
    cases DT.resolvePath pid with
    | none => exact ⟨(hpid_b pid hp).1, (hpid_b pid hp).2, by simp⟩
    | some P => exact ⟨(hpid_b pid hp).1, (hpid_b pid hp).2, fun _ hk ↦ hfr_le (a := v) hk⟩
  · calc (cor41FLabel DT vid rev v).explicit.length
        ≤ (DT.explicitPeers v).toList.length * (200 * (D + 2) ^ 4) :=
          length_flatMap_le_mul _ _ fun _ _ ↦ by simpa using hrel_len
      _ ≤ 12 * (D + 2) ^ 2 * (200 * (D + 2) ^ 4) := Nat.mul_le_mul_right _ hexp_len
      _ ≤ 2500 * (D + 2) ^ 6 := by nlinarith [pow_nonneg (Nat.zero_le (D + 2)) 6]
  · intro e he; simp only [cor41FLabel, List.mem_flatMap, List.mem_map] at he
    obtain ⟨s, _, pid, hp, rfl⟩ := he
    cases DT.resolvePath pid with
    | none => exact ⟨le_of_lt (vid s).isLt, (hpid_b pid hp).1, (hpid_b pid hp).2, by simp⟩
    | some P => exact ⟨le_of_lt (vid s).isLt, (hpid_b pid hp).1, (hpid_b pid hp).2,
        fun _ hk ↦ hfr_le (a := v) hk⟩
  · calc (cor41FLabel DT vid rev v).pairEntries.length
        ≤ (DT.ancPiecesList v).length * (2 * (30 * (D + 2) ^ 3 * (200 * (D + 2) ^ 4))) :=
          length_flatMap_le_mul _ _ fun a _ ↦
            le_trans (length_flatMap_le_mul _ _ fun b _ ↦
              le_trans (length_flatMap_le_mul _ _ fun _ _ ↦ by simpa using hrel_len)
                (by rw [List.length_finRange]; exact Nat.mul_le_mul_right _ (hbdry (a ++ [b]))))
              (by simp)
      _ ≤ 2 * (D + 2) * (2 * (30 * (D + 2) ^ 3 * (200 * (D + 2) ^ 4))) :=
          Nat.mul_le_mul_right _ hanc_len
      _ = 24000 * (D + 2) ^ 8 := by ring
  · intro e he; simp only [cor41FLabel, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_finRange, true_and] at he
    obtain ⟨a, ha, b, _, ⟨j, hj⟩, pid, hp, rfl⟩ := he
    have ha_le := DT.length_le_depth_of_mem_ancPiecesList ha
    have hj_le := le_trans (le_of_lt hj) (hbdry (a ++ [b]))
    cases hr : DT.resolvePath pid with
    | none => exact ⟨by simp; omega, hj_le, (hpid_b pid hp).1, (hpid_b pid hp).2, by simp, by simp⟩
    | some P =>
      dsimp only
      cases hfg : (dirPath P rev).firstReach Set.univ v with
      | none => exact ⟨by simp; omega, hj_le, (hpid_b pid hp).1, (hpid_b pid hp).2, by simp,
        by simp⟩
      | some y =>
        refine ⟨by simp; omega, hj_le, (hpid_b pid hp).1, (hpid_b pid hp).2,
          fun _ hk ↦ hftp_le hk, fun k hk ↦ ?_⟩
        dsimp only at hk
        cases hm : maxSameFirst (dirDigraph G rev)
            (dirPath ((DT.bdrySubPaths (a ++ [b]))[j]'hj).path rev) (dirPath P rev) y with
        | none => simp [hm] at hk
        | some u =>
          simp only [hm] at hk; split_ifs at hk with hu
          exact hfr_le (a := v) hk

end Cor41Labeling

end Papers.arxiv_2307_07222
