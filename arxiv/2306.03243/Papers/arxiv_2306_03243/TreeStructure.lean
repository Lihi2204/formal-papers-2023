module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nazanin Hasheminejad, Pouria Ramazi,
   "Equilibration of Coordinating Imitation and Best-Response Dynamics", arXiv:2306.03243 (v1),
   https://arxiv.org/abs/2306.03243v1, DOI: https://doi.org/10.1109/LCSYS.2023.3292049. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2306_03243.CoreLemmas
public import Papers.arxiv_2306_03243.Sections

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith

/-!
# Finite Tree Path Decomposition, Branches, and Golden Branches

This file develops pure graph-theoretic structural results on finite trees `G : SimpleGraph V`
for `arXiv:2306.03243v1`:

1. Helper bounds on `SimpleGraph.IsBranchVertex` and `ncard` degrees (`≤ 2`).
2. Maximal non-branching paths (`branchList`, `BranchPath`, `branchPath`) starting along an edge
   `(r, w)` and terminating either at a leaf or at another branch vertex (`G.IsBranchVertex`),
   together with `AdmitsLinearGraph` embeddings (`BranchPath.admitsLinearGraph`,
   `BranchPath.admitsLinearGraph_tail`), degree bounds (`BranchPath.ncard_vert_le_two`), and
   sparse-tree length bounds (`4 ≤ len` when connecting distinct branch vertices).
3. The two-cycle / golden-branch theorem (`exists_branch_endpoint_not_mem_or_golden_branch`):
   given a nonempty finite subset `U` of branch vertices and one outgoing branch per `u ∈ U`,
   either some branch exits `U` or two distinct vertices in `U` share the exact same branch
   in opposite directions.
4. Vertex coverage (`exists_branch_mem_of_not_branching`): in any finite tree with at least one
   branch vertex, every non-branching vertex lies on a maximal branch from a branch vertex.

## Source correspondence

Supports Section 3.3 (`sec_starlikes`, `main.tex:436-628`) and Section 3.4 (`main.tex:634-663`) of
`arXiv:2306.03243v1`.

## Formalization Notes

None in the declarations of this file.
-/

public section

namespace Papers.arxiv_2306_03243

/-! ### Helper API for neighbor counts and degrees -/

private theorem ncard_neighborSet_eq_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    (G.neighborSet v).ncard = G.degree v := by
  simp

private theorem isBranchVertex_iff_ncard {V : Type*} [Finite V] {G : SimpleGraph V} {v : V} :
    G.IsBranchVertex v ↔ 2 < (G.neighborSet v).ncard :=
  isBranchVertex_iff_two_lt_ncard (Set.toFinite _)

private theorem exists_other_adj_of_two_le_ncard {V : Type*} (G : SimpleGraph V)
    {v u : V} (hdeg : 2 ≤ (G.neighborSet v).ncard) :
    ∃ w : V, G.Adj v w ∧ w ≠ u := by
  by_contra hall
  push Not at hall
  have hsub : G.neighborSet v ⊆ {u} := fun w hw ↦ Set.mem_singleton_iff.mpr (hall w hw)
  have h1 : ({u} : Set V).ncard = 1 := Set.ncard_singleton u
  have hle : (G.neighborSet v).ncard ≤ ({u} : Set V).ncard :=
    Set.ncard_le_ncard hsub (Set.finite_singleton u)
  omega

private theorem exists_unique_other_adj_of_ncard_eq_two {V : Type*} (G : SimpleGraph V)
    {v u : V} (hdeg : (G.neighborSet v).ncard = 2) (hadj : G.Adj v u) :
    ∃! w : V, G.Adj v w ∧ w ≠ u := by
  obtain ⟨w, hw_adj, hw_ne⟩ := exists_other_adj_of_two_le_ncard G (v := v) (u := u) (by omega)
  refine ⟨w, ⟨hw_adj, hw_ne⟩, ?_⟩
  rintro z ⟨hz_adj, hz_ne⟩
  by_contra hzw
  have hsub : ({u, w, z} : Set V) ⊆ G.neighborSet v := by
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · exact hadj
    · exact hw_adj
    · exact hz_adj
  have hfin : (G.neighborSet v).Finite := Set.finite_of_ncard_pos (by omega)
  have hcard3 : ({u, w, z} : Set V).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_pair (Ne.symm hzw)]
    simp [hw_ne.symm, hz_ne.symm]
  have hle := Set.ncard_le_ncard hsub hfin
  omega

/-! ### 1. Leaves in finite trees -/

/-- Every finite tree with at least two vertices has at least two distinct leaves. -/
theorem IsTree.exists_two_leaves {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (hcard : 2 ≤ Fintype.card V) :
    ∃ u v : V, u ≠ v ∧ (G.neighborSet u).ncard = 1 ∧ (G.neighborSet v).ncard = 1 := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv, hu, hv⟩ := hG.exists_ne_and_degree_eq_one
  refine ⟨u, v, huv, ?_, ?_⟩
  · simpa [ncard_neighborSet_eq_degree] using hu
  · simpa [ncard_neighborSet_eq_degree] using hv

/-! ### 2. Maximal non-branching paths (`branchList` and `BranchPath`) -/

/-- When `cur` has degree `2` and `prev` is a neighbor of `cur`, returns the unique other neighbor
of `cur` distinct from `prev`. -/
noncomputable def otherNeighbor {V : Type*} (G : SimpleGraph V) (cur prev : V) : V :=
  let _ : Decidable (∃ z : V, G.Adj cur z ∧ z ≠ prev) := Classical.propDecidable _
  if h : ∃ z : V, G.Adj cur z ∧ z ≠ prev then Classical.choose h else prev

private theorem otherNeighbor_spec {V : Type*} (G : SimpleGraph V)
    {cur prev : V} (hdeg : (G.neighborSet cur).ncard = 2) (hadj : G.Adj cur prev) :
    G.Adj cur (otherNeighbor G cur prev) ∧ otherNeighbor G cur prev ≠ prev ∧
      ∀ y : V, G.Adj cur y → y ≠ prev → y = otherNeighbor G cur prev := by
  obtain ⟨w, ⟨hw_adj, hw_ne⟩, hw_uniq⟩ := exists_unique_other_adj_of_ncard_eq_two G hdeg hadj
  have hex : ∃ z : V, G.Adj cur z ∧ z ≠ prev := ⟨w, hw_adj, hw_ne⟩
  have hdef : otherNeighbor G cur prev = Classical.choose hex := by
    unfold otherNeighbor
    simp only [hex, ↓reduceDIte]
  rw [hdef]
  have hspec := Classical.choose_spec hex
  refine ⟨hspec.1, hspec.2, fun y hy_adj hy_ne ↦ ?_⟩
  exact (hw_uniq y ⟨hy_adj, hy_ne⟩).trans (hw_uniq _ hspec).symm

/-- Iteratively extends a non-branching walk starting from `(prev, cur)` through degree-`2`
vertices until reaching a vertex of degree `≠ 2` (or exhausting `fuel`). -/
noncomputable def branchTail {V : Type*} (G : SimpleGraph V) : ℕ → V → V → List V
  | 0, _, cur => [cur]
  | fuel + 1, prev, cur =>
    let _ : Decidable ((G.neighborSet cur).ncard = 2) := Classical.propDecidable _
    if (G.neighborSet cur).ncard = 2 then
      cur :: branchTail G fuel cur (otherNeighbor G cur prev)
    else
      [cur]

/-- The maximal non-branching vertex list starting at `r`, stepping to `w`, and continuing
through degree-`2` vertices until reaching a leaf or another branching agent. -/
noncomputable def branchList {V : Type*} [Fintype V] (G : SimpleGraph V) (r w : V) : List V :=
  r :: branchTail G (Fintype.card V) r w

private theorem dist_lt_card_of_isTree {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (r x : V) :
    G.dist r x < Fintype.card V := by
  obtain ⟨p, hp, hlen⟩ := hG.connected.exists_path_of_dist r x
  rw [← hlen]
  exact hp.length_lt

private theorem dist_otherNeighbor_eq {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) {r prev cur : V} (hadj : G.Adj prev cur)
    (hdist : G.dist r prev + 1 = G.dist r cur) (hdeg : (G.neighborSet cur).ncard = 2) :
    G.dist r cur + 1 = G.dist r (otherNeighbor G cur prev) := by
  classical
  obtain ⟨hadj_cz, hz_ne, _⟩ := otherNeighbor_spec G hdeg hadj.symm
  rcases hG.dist_eq_dist_add_one_of_adj r hadj_cz with h1 | h2
  · exfalso
    obtain ⟨pz, hpz, hlenz⟩ := hG.connected.exists_path_of_dist r (otherNeighbor G cur prev)
    obtain ⟨pp, hpp, hlenp⟩ := hG.connected.exists_path_of_dist r prev
    have hcur_not_pz : cur ∉ pz.support := by
      intro hmem
      have hle := G.dist_le (pz.takeUntil cur hmem)
      have hlen_le := SimpleGraph.Walk.length_takeUntil_le_length pz hmem
      omega
    have hcur_not_pp : cur ∉ pp.support := by
      intro hmem
      have hle := G.dist_le (pp.takeUntil cur hmem)
      have hlen_le := SimpleGraph.Walk.length_takeUntil_le_length pp hmem
      omega
    let q1 : G.Walk r cur := pz.concat hadj_cz.symm
    let q2 : G.Walk r cur := pp.concat hadj
    have hq1 : q1.IsPath := hpz.concat hcur_not_pz hadj_cz.symm
    have hq2 : q2.IsPath := hpp.concat hcur_not_pp hadj
    have heq : (⟨q1, hq1⟩ : G.Path r cur) = ⟨q2, hq2⟩ :=
      hG.isAcyclic.subsingleton_path r cur |>.elim _ _
    have hwalk_eq : q1 = q2 := Subtype.mk.inj heq
    have hpen := congrArg SimpleGraph.Walk.penultimate hwalk_eq
    simp only [q1, q2, SimpleGraph.Walk.penultimate_concat] at hpen
    exact hz_ne hpen
  · exact h2.symm

private theorem branchTail_spec {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) :
    ∀ (fuel : ℕ) (prev cur : V),
      G.Adj prev cur →
      G.dist r prev + 1 = G.dist r cur →
      Fintype.card V ≤ G.dist r prev + fuel →
      let L := branchTail G fuel prev cur
      1 ≤ L.length ∧
      (∀ (h0 : 0 < L.length), L[0] = cur) ∧
      (∀ i : ℕ, (hi : i < L.length) → G.dist r L[i] = G.dist r cur + i) ∧
      (∀ i : ℕ, (hi : i + 1 < L.length) → G.Adj L[i] L[i + 1]) ∧
      (∀ i : ℕ, (hi : i + 1 < L.length) → (G.neighborSet L[i]).ncard = 2) ∧
      ∀ (hl : L.length - 1 < L.length), (G.neighborSet (L[L.length - 1]'hl)).ncard ≠ 2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro prev cur _ hdist hfuel
    have hlt := dist_lt_card_of_isTree hG r cur
    omega
  | succ fuel ih =>
    intro prev cur hadj hdist hfuel
    dsimp only [branchTail]
    split_ifs with hdeg
    · set z := otherNeighbor G cur prev
      obtain ⟨hadj_cz, _, _⟩ := otherNeighbor_spec G hdeg hadj.symm
      have hdist_z : G.dist r cur + 1 = G.dist r z :=
        dist_otherNeighbor_eq hG hadj hdist hdeg
      have hfuel_z : Fintype.card V ≤ G.dist r cur + fuel := by omega
      obtain ⟨hlen_t, h0_t, hdist_t, hadj_t, hdeg_t, hend_t⟩ :=
        ih cur z hadj_cz hdist_z hfuel_z
      refine ⟨by simp, fun _ ↦ rfl, ?_, ?_, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero => simp
        | succ i =>
          simp only [List.getElem_cons_succ]
          have hi' : i < (branchTail G fuel cur z).length := by simpa using hi
          rw [hdist_t i hi']
          omega
      · intro i hi
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          rw [h0_t (by omega)]
          exact hadj_cz
        | succ i =>
          simp only [List.getElem_cons_succ]
          exact hadj_t i (by simpa using hi)
      · intro i hi
        cases i with
        | zero => exact hdeg
        | succ i =>
          simp only [List.getElem_cons_succ]
          exact hdeg_t i (by simpa using hi)
      · intro hl
        have hlen_cons : (cur :: branchTail G fuel cur z).length =
            (branchTail G fuel cur z).length + 1 := rfl
        have hlt_tail : (branchTail G fuel cur z).length - 1 <
            (branchTail G fuel cur z).length := by omega
        have hget :
            (cur :: branchTail G fuel cur z)[(cur :: branchTail G fuel cur z).length - 1]'hl =
            (branchTail G fuel cur z)[(branchTail G fuel cur z).length - 1]'hlt_tail := by
          have hsub_eq : (cur :: branchTail G fuel cur z).length - 1 =
              ((branchTail G fuel cur z).length - 1) + 1 := by omega
          simp only [hsub_eq, List.getElem_cons_succ]
        rw [hget]
        exact hend_t hlt_tail
    · refine ⟨by simp, fun _ ↦ rfl, ?_, ?_, ?_, ?_⟩
      · intro i hi
        simp only [List.length_singleton] at hi
        have hi0 : i = 0 := by omega
        subst hi0
        simp
      · intro i hi
        simp only [List.length_singleton] at hi
        omega
      · intro i hi
        simp only [List.length_singleton] at hi
        omega
      · intro _
        exact hdeg

/-- A maximal non-branching simple path in `G` starting along an edge `(r, w)` and ending at
either a leaf (`(G.neighborSet _).ncard = 1`) or another branching agent. -/
structure BranchPath {V : Type*} (G : SimpleGraph V) (r w : V) where
  /-- Number of vertices along the branch, including `r` and the terminal vertex. -/
  len : ℕ
  /-- Every branch contains at least the starting vertex `r` and its neighbor `w`. -/
  two_le_len : 2 ≤ len
  /-- Indexed sequence of vertices along the branch. -/
  vert : Fin len → V
  /-- Starts at `r`. -/
  vert_zero : ∀ (h0 : 0 < len), vert ⟨0, h0⟩ = r
  /-- First step is `w`. -/
  vert_one : ∀ (h1 : 1 < len), vert ⟨1, h1⟩ = w
  /-- All vertices along the branch are distinct. -/
  injective : Function.Injective vert
  /-- Consecutive vertices along the branch are adjacent in `G`. -/
  adj : ∀ (i : ℕ) (hi0 : i < len) (hi1 : i + 1 < len),
    G.Adj (vert ⟨i, hi0⟩) (vert ⟨i + 1, hi1⟩)
  /-- Every strictly interior vertex has degree `2`. -/
  interior_ncard : ∀ (i : ℕ) (hi : i < len), 0 < i → i + 1 < len →
    (G.neighborSet (vert ⟨i, hi⟩)).ncard = 2
  /-- The terminal vertex is either a leaf or a branch vertex. -/
  end_leaf_or_branching : ∀ (hl : len - 1 < len),
    (G.neighborSet (vert ⟨len - 1, hl⟩)).ncard = 1 ∨
      G.IsBranchVertex (vert ⟨len - 1, hl⟩)

/-- The terminal vertex of a `BranchPath`. -/
def BranchPath.endPt {V : Type*} {G : SimpleGraph V} {r w : V} (B : BranchPath G r w) : V :=
  B.vert ⟨B.len - 1, by have := B.two_le_len; omega⟩

theorem BranchPath.endPt_eq {V : Type*} {G : SimpleGraph V} {r w : V} (B : BranchPath G r w) :
    B.endPt = B.vert ⟨B.len - 1, by have := B.two_le_len; omega⟩ := by
  unfold BranchPath.endPt
  rfl

/-- The penultimate vertex of a `BranchPath` (just before `endPt`). -/
def BranchPath.penultimate {V : Type*} {G : SimpleGraph V} {r w : V} (B : BranchPath G r w) : V :=
  B.vert ⟨B.len - 2, by have := B.two_le_len; omega⟩

theorem BranchPath.penultimate_eq {V : Type*} {G : SimpleGraph V} {r w : V} (B : BranchPath G r w) :
    B.penultimate = B.vert ⟨B.len - 2, by have := B.two_le_len; omega⟩ := by
  unfold BranchPath.penultimate
  rfl

theorem BranchPath.adj_penultimate_endPt {V : Type*} {G : SimpleGraph V} {r w : V}
    (B : BranchPath G r w) :
    G.Adj B.penultimate B.endPt := by
  have h2 := B.two_le_len
  have h : (B.len - 2) + 1 < B.len := by omega
  have hadj := B.adj (B.len - 2) (by omega) h
  have hidx : (⟨(B.len - 2) + 1, h⟩ : Fin B.len) = ⟨B.len - 1, by omega⟩ := by
    ext
    dsimp
    omega
  rwa [hidx] at hadj

theorem BranchPath.endPt_ne_start {V : Type*} {G : SimpleGraph V} {r w : V}
    (B : BranchPath G r w) :
    B.endPt ≠ r := by
  have h2 := B.two_le_len
  have h0 := B.vert_zero (by omega)
  intro hEq
  have hfin := B.injective (hEq.trans h0.symm)
  have hval := congrArg Fin.val hfin
  dsimp at hval
  omega

/-- Construct the canonical maximal `BranchPath` in a finite tree `G` starting along `G.Adj r w`. -/
noncomputable def branchPath {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    {r w : V} (hadj : G.Adj r w) : BranchPath G r w := by
  have hdist0 : G.dist r r + 1 = G.dist r w := by
    rw [SimpleGraph.dist_self, G.dist_eq_one_iff_adj.mpr hadj]
  have hfuel0 : Fintype.card V ≤ G.dist r r + Fintype.card V := by omega
  obtain ⟨hlen_t, h0_t, hdist_t, hadj_t, hdeg_t, hend_t⟩ :=
    branchTail_spec hG r (Fintype.card V) r w hadj hdist0 hfuel0
  set tail := branchTail G (Fintype.card V) r w
  have hlen_cons : (r :: tail).length = tail.length + 1 := rfl
  have hlen : 2 ≤ (r :: tail).length := by omega
  have h0 : ∀ (h0 : 0 < (r :: tail).length), (r :: tail)[0] = r := fun _ ↦ rfl
  have h1 : ∀ (h1 : 1 < (r :: tail).length), (r :: tail)[1] = w := by
    intro _
    simp only [List.getElem_cons_succ]
    exact h0_t hlen_t
  have hdist_L : ∀ i : ℕ, (hi : i < (r :: tail).length) → G.dist r (r :: tail)[i] = i := by
    intro i hi
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.getElem_cons_succ]
      have hi' : i < tail.length := by omega
      rw [hdist_t i hi', G.dist_eq_one_iff_adj.mpr hadj]
      omega
  have hinj : Function.Injective (fun i : Fin (r :: tail).length ↦ (r :: tail)[i]) := by
    intro i j hEq
    dsimp only at hEq
    have hd1 := hdist_L i.val i.isLt
    have hd2 := hdist_L j.val j.isLt
    have hd : G.dist r (r :: tail)[i.val] = G.dist r (r :: tail)[j.val] := congrArg (G.dist r) hEq
    omega
  have hadj_L : ∀ (i : ℕ) (hi0 : i < (r :: tail).length) (hi1 : i + 1 < (r :: tail).length),
      G.Adj (r :: tail)[i] (r :: tail)[i + 1] := by
    intro i hi0 hi1
    cases i with
    | zero =>
      rw [h0 hi0, h1 hi1]
      exact hadj
    | succ i =>
      simp only [List.getElem_cons_succ]
      exact hadj_t i (by simpa using hi1)
  have hint_L : ∀ (i : ℕ) (hi : i < (r :: tail).length), 0 < i → i + 1 < (r :: tail).length →
      (G.neighborSet (r :: tail)[i]).ncard = 2 := by
    intro i _ hi0 hi1
    cases i with
    | zero => omega
    | succ i =>
      simp only [List.getElem_cons_succ]
      exact hdeg_t i (by simpa using hi1)
  have hend_ne2 : ∀ (hl : (r :: tail).length - 1 < (r :: tail).length),
      (G.neighborSet ((r :: tail)[(r :: tail).length - 1]'hl)).ncard ≠ 2 := by
    intro hl
    have hlt_tail : tail.length - 1 < tail.length := by omega
    have hget : (r :: tail)[(r :: tail).length - 1]'hl = tail[tail.length - 1]'hlt_tail := by
      have hsub_eq : (r :: tail).length - 1 = (tail.length - 1) + 1 := by omega
      simp only [hsub_eq, List.getElem_cons_succ]
    rw [hget]
    exact hend_t hlt_tail
  have hend_pos : ∀ (hl : (r :: tail).length - 1 < (r :: tail).length),
      1 ≤ (G.neighborSet ((r :: tail)[(r :: tail).length - 1]'hl)).ncard := by
    intro hl
    classical
    rw [ncard_neighborSet_eq_degree]
    have hprev_lt : (r :: tail).length - 2 < (r :: tail).length := by omega
    have hsub : ((r :: tail).length - 2) + 1 < (r :: tail).length := by omega
    have ha := hadj_L ((r :: tail).length - 2) hprev_lt hsub
    have hget_eq : (r :: tail)[((r :: tail).length - 2) + 1]'hsub =
        (r :: tail)[(r :: tail).length - 1]'hl := by
      congr 1
      omega
    rw [hget_eq] at ha
    exact ha.degree_pos_right
  refine
    { len := (branchList G r w).length
      two_le_len := hlen
      vert := fun i ↦ (branchList G r w)[i]
      vert_zero := h0
      vert_one := h1
      injective := hinj
      adj := hadj_L
      interior_ncard := hint_L
      end_leaf_or_branching := by
        intro hl
        have hpos := hend_pos hl
        have hne := hend_ne2 hl
        change (G.neighborSet ((r :: tail)[(r :: tail).length - 1]'hl)).ncard = 1 ∨
          G.IsBranchVertex ((r :: tail)[(r :: tail).length - 1]'hl)
        rw [isBranchVertex_iff_ncard]
        omega }

private theorem BranchPath.dist_start_aux {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    {r w : V} (B : BranchPath G r w) :
    ∀ (k : ℕ) (hk : k < B.len), G.dist r (B.vert ⟨k, hk⟩) = k := by
  have h2 := B.two_le_len
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    cases k with
    | zero =>
      rw [B.vert_zero hk, SimpleGraph.dist_self]
    | succ k =>
      have hk_lt : k < B.len := by omega
      have hadj_k : G.Adj (B.vert ⟨k, hk_lt⟩) (B.vert ⟨k + 1, hk⟩) := B.adj k hk_lt hk
      have ihk : G.dist r (B.vert ⟨k, hk_lt⟩) = k := ih k (by omega) hk_lt
      rcases hG.dist_eq_dist_add_one_of_adj r hadj_k with h1 | h2'
      · exfalso
        cases k with
        | zero =>
          have h0_eq : B.vert ⟨0, hk_lt⟩ = r := B.vert_zero hk_lt
          have h1_eq : B.vert ⟨1, hk⟩ = w := B.vert_one hk
          have hadj_rw : G.Adj r w := by
            have ha : G.Adj (B.vert ⟨0, hk_lt⟩) (B.vert ⟨1, hk⟩) := hadj_k
            rwa [h0_eq, h1_eq] at ha
          have h1' : G.dist r (B.vert ⟨0, hk_lt⟩) = G.dist r (B.vert ⟨1, hk⟩) + 1 := h1
          rw [h0_eq, h1_eq, SimpleGraph.dist_self, G.dist_eq_one_iff_adj.mpr hadj_rw] at h1'
          omega
        | succ k' =>
          have hk'_lt : k' < B.len := by omega
          have hadj_k' : G.Adj (B.vert ⟨k', hk'_lt⟩) (B.vert ⟨k' + 1, hk_lt⟩) :=
            B.adj k' hk'_lt hk_lt
          have hdeg_k : (G.neighborSet (B.vert ⟨k' + 1, hk_lt⟩)).ncard = 2 :=
            B.interior_ncard (k' + 1) hk_lt (by omega) hk
          have hne_prev : B.vert ⟨k' + 2, hk⟩ ≠ B.vert ⟨k', hk'_lt⟩ := by
            intro hEq
            have hfin := B.injective hEq
            have hv := congrArg Fin.val hfin
            dsimp at hv
            omega
          obtain ⟨z, ⟨_, _⟩, hz_uniq⟩ :=
            exists_unique_other_adj_of_ncard_eq_two G hdeg_k hadj_k'.symm
          have heq_z : B.vert ⟨k' + 2, hk⟩ = z :=
            hz_uniq _ ⟨hadj_k, hne_prev⟩
          have ihk' : G.dist r (B.vert ⟨k', hk'_lt⟩) = k' := ih k' (by omega) hk'_lt
          have hdist_z := dist_otherNeighbor_eq hG (r := r) hadj_k' (by omega) hdeg_k
          have hother_eq : otherNeighbor G (B.vert ⟨k' + 1, hk_lt⟩) (B.vert ⟨k', hk'_lt⟩) = z := by
            obtain ⟨ha1, ha2, _⟩ := otherNeighbor_spec G hdeg_k hadj_k'.symm
            exact hz_uniq _ ⟨ha1, ha2⟩
          rw [hother_eq, ← heq_z] at hdist_z
          have h1' : G.dist r (B.vert ⟨k' + 1, hk_lt⟩) =
              G.dist r (B.vert ⟨k' + 2, hk⟩) + 1 := h1
          omega
      · omega

theorem BranchPath.dist_start {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    {r w : V} (B : BranchPath G r w) (i : Fin B.len) :
    G.dist r (B.vert i) = i.val :=
  B.dist_start_aux hG i.val i.isLt

/-- In a sparse tree, any branch connecting two distinct branch vertices has at least `4`
vertices (distance at least `3`), so its first two interior vertices after `r` are distinct and
have degree `2`. -/
theorem BranchPath.four_le_len_of_isSparseTree {V : Type*} {G : SimpleGraph V}
    (hSp : IsSparseTree G) {r w : V} (hr : G.IsBranchVertex r) (B : BranchPath G r w)
    (hend : G.IsBranchVertex B.endPt) :
    4 ≤ B.len := by
  have h2 := B.two_le_len
  rw [isSparseTree_def] at hSp
  have hne : r ≠ B.endPt := B.endPt_ne_start.symm
  have hdist_gt : 2 < G.dist r B.endPt := hSp.2 r B.endPt hne hr hend
  have hdist_eq : G.dist r B.endPt = B.len - 1 := B.dist_start hSp.1 ⟨B.len - 1, by omega⟩
  omega

/-- In a sparse tree, every neighbor `w` of a branch vertex `r` has degree at most `2`. -/
theorem IsSparseTree.ncard_neighbor_le_two {V : Type*} {G : SimpleGraph V} [Finite V]
    (hSp : IsSparseTree G) {r w : V} (hr : G.IsBranchVertex r) (hadj : G.Adj r w) :
    (G.neighborSet w).ncard ≤ 2 := by
  rw [isSparseTree_def] at hSp
  by_contra hgt
  push Not at hgt
  have hw : G.IsBranchVertex w := (isBranchVertex_iff_two_lt_ncard (Set.toFinite _)).mpr hgt
  have hne : r ≠ w := G.ne_of_adj hadj
  have hdist_gt : 2 < G.dist r w := hSp.2 r w hne hr hw
  have hdist_eq : G.dist r w = 1 := G.dist_eq_one_iff_adj.mpr hadj
  omega

/-- In a sparse tree, any vertex `z ≠ r` at distance `2` from a branch vertex `r` also has
degree at most `2`. -/
theorem IsSparseTree.ncard_second_neighbor_le_two {V : Type*} {G : SimpleGraph V} [Finite V]
    (hSp : IsSparseTree G) {r w z : V} (hr : G.IsBranchVertex r)
    (hadj1 : G.Adj r w) (hadj2 : G.Adj w z) (hzr : z ≠ r) :
    (G.neighborSet z).ncard ≤ 2 := by
  rw [isSparseTree_def] at hSp
  by_contra hgt
  push Not at hgt
  have hz : G.IsBranchVertex z := (isBranchVertex_iff_two_lt_ncard (Set.toFinite _)).mpr hgt
  have hdist_gt : 2 < G.dist r z := hSp.2 r z hzr.symm hr hz
  let walk : G.Walk r z := SimpleGraph.Walk.cons hadj1 (SimpleGraph.Walk.cons hadj2 .nil)
  have hdist_le : G.dist r z ≤ 2 := G.dist_le walk
  omega

/-- Reversing a `BranchPath` between two branch vertices yields a `BranchPath` in the opposite
direction. -/
def BranchPath.reverse {V : Type*} {G : SimpleGraph V} {r w : V}
    (hr : G.IsBranchVertex r) (B : BranchPath G r w) (hend : G.IsBranchVertex B.endPt) :
    BranchPath G B.endPt B.penultimate where
  len := B.len
  two_le_len := B.two_le_len
  vert := fun i ↦ B.vert (Fin.rev i)
  vert_zero h0 := by
    let _ := hend
    have h2 := B.two_le_len
    apply congrArg B.vert
    ext
    simp [Fin.val_rev]
  vert_one h1 := by
    have h2 := B.two_le_len
    apply congrArg B.vert
    ext
    simp [Fin.val_rev]
  injective := B.injective.comp Fin.rev_injective
  adj := by
    intro i hi0 hi1
    have h2 := B.two_le_len
    have hj : (B.len - (i + 2)) + 1 < B.len := by omega
    have hadj := (B.adj (B.len - (i + 2)) (by omega) hj).symm
    have hi1' : Fin.rev (⟨i, hi0⟩ : Fin B.len) = ⟨(B.len - (i + 2)) + 1, hj⟩ := by
      ext
      simp only [Fin.val_rev]
      omega
    have hi2' : Fin.rev (⟨i + 1, hi1⟩ : Fin B.len) = ⟨B.len - (i + 2), by omega⟩ := by
      ext
      simp [Fin.val_rev]
    rw [hi1', hi2']
    exact hadj
  interior_ncard := by
    intro i hi hi0 hi1
    have h2 := B.two_le_len
    have hrev := B.interior_ncard (B.len - 1 - i) (by omega) (by omega) (by omega)
    have hidx : Fin.rev (⟨i, hi⟩ : Fin B.len) = ⟨B.len - 1 - i, by omega⟩ := by
      ext
      simp only [Fin.val_rev]
      omega
    rw [hidx]
    exact hrev
  end_leaf_or_branching := by
    intro hl
    right
    have h2 := B.two_le_len
    have hrev : Fin.rev (⟨B.len - 1, hl⟩ : Fin B.len) = ⟨0, by omega⟩ := by
      ext
      simp only [Fin.val_rev]
      omega
    rw [hrev, B.vert_zero (by omega)]
    exact hr

/-- Uniqueness of maximal non-branching paths starting along a given edge `(r, w)`. -/
theorem BranchPath.unique {V : Type*} {G : SimpleGraph V}
    {r w : V} (B₁ B₂ : BranchPath G r w) :
    ∃ hlen : B₁.len = B₂.len,
      ∀ i : Fin B₁.len, B₁.vert i = B₂.vert ⟨i.val, hlen ▸ i.isLt⟩ := by
  have h2_1 := B₁.two_le_len
  have h2_2 := B₂.two_le_len
  have hprefix : ∀ (k : ℕ) (hk1 : k < B₁.len) (hk2 : k < B₂.len),
      B₁.vert ⟨k, hk1⟩ = B₂.vert ⟨k, hk2⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk1 hk2
      cases k with
      | zero =>
        rw [B₁.vert_zero hk1, B₂.vert_zero hk2]
      | succ k =>
        cases k with
        | zero =>
          rw [B₁.vert_one hk1, B₂.vert_one hk2]
        | succ k' =>
          have hk_lt1 : k' + 1 < B₁.len := by omega
          have hk_lt2 : k' + 1 < B₂.len := by omega
          have hprev_lt1 : k' < B₁.len := by omega
          have hprev_lt2 : k' < B₂.len := by omega
          have heq_cur := ih (k' + 1) (by omega) hk_lt1 hk_lt2
          have heq_prev := ih k' (by omega) hprev_lt1 hprev_lt2
          have hdeg1 : (G.neighborSet (B₁.vert ⟨k' + 1, hk_lt1⟩)).ncard = 2 :=
            B₁.interior_ncard (k' + 1) hk_lt1 (by omega) hk1
          have hadj_prev : G.Adj (B₁.vert ⟨k' + 1, hk_lt1⟩) (B₁.vert ⟨k', hprev_lt1⟩) :=
            (B₁.adj k' hprev_lt1 hk_lt1).symm
          obtain ⟨z, ⟨_, _⟩, hz_uniq⟩ :=
            exists_unique_other_adj_of_ncard_eq_two G hdeg1 hadj_prev
          have hadj1 : G.Adj (B₁.vert ⟨k' + 1, hk_lt1⟩) (B₁.vert ⟨k' + 2, hk1⟩) :=
            B₁.adj (k' + 1) hk_lt1 hk1
          have hne1 : B₁.vert ⟨k' + 2, hk1⟩ ≠ B₁.vert ⟨k', hprev_lt1⟩ := by
            intro hEq
            have hv := congrArg Fin.val (B₁.injective hEq)
            dsimp at hv
            omega
          have hadj2 : G.Adj (B₁.vert ⟨k' + 1, hk_lt1⟩) (B₂.vert ⟨k' + 2, hk2⟩) := by
            rw [heq_cur]
            exact B₂.adj (k' + 1) hk_lt2 hk2
          have hne2 : B₂.vert ⟨k' + 2, hk2⟩ ≠ B₁.vert ⟨k', hprev_lt1⟩ := by
            rw [heq_prev]
            intro hEq
            have hv := congrArg Fin.val (B₂.injective hEq)
            dsimp at hv
            omega
          exact (hz_uniq _ ⟨hadj1, hne1⟩).trans (hz_uniq _ ⟨hadj2, hne2⟩).symm
  have hlen : B₁.len = B₂.len := by
    by_contra hne_len
    wlog hlt : B₁.len < B₂.len with H
    · exact H B₂ B₁ h2_2 h2_1 (fun k a b ↦ (hprefix k b a).symm) (Ne.symm hne_len) (by omega)
    have hend_lt2 : B₁.len - 1 < B₂.len := by omega
    have heq_end := hprefix (B₁.len - 1) (by omega) hend_lt2
    have hdeg2 : (G.neighborSet (B₂.vert ⟨B₁.len - 1, hend_lt2⟩)).ncard = 2 :=
      B₂.interior_ncard (B₁.len - 1) hend_lt2 (by omega) (by omega)
    rw [← heq_end] at hdeg2
    have hfin2 : (G.neighborSet (B₁.vert ⟨B₁.len - 1, by omega⟩)).Finite :=
      Set.finite_of_ncard_pos (by omega)
    rcases B₁.end_leaf_or_branching (by omega) with h1 | hgt2
    · omega
    · rw [isBranchVertex_iff_two_lt_ncard hfin2] at hgt2
      omega
  refine ⟨hlen, fun i ↦ hprefix i.val i.isLt (hlen ▸ i.isLt)⟩

private def branchWalkFrom {V : Type*} {G : SimpleGraph V} {r w : V}
    (B : BranchPath G r w) : ∀ (rem k : ℕ) (hk : k < B.len) (_hsum : k + rem = B.len - 1),
    G.Walk (B.vert ⟨k, hk⟩) B.endPt
  | 0, k, hk, _hsum =>
    SimpleGraph.Walk.nil.copy
      (by
        dsimp [BranchPath.endPt]
        congr 2
        omega)
      rfl
  | rem + 1, k, hk, hsum =>
    have hk1 : k + 1 < B.len := by omega
    SimpleGraph.Walk.cons (B.adj k hk hk1) (branchWalkFrom B rem (k + 1) hk1 (by omega))

/-- Convert a `BranchPath` into a simple `G.Walk` from `r` to `B.endPt`. -/
def BranchPath.toWalk {V : Type*} {G : SimpleGraph V} {r w : V} (B : BranchPath G r w) :
    G.Walk r B.endPt :=
  have h2 := B.two_le_len
  (branchWalkFrom B (B.len - 1) 0 (by omega) (by omega)).copy (B.vert_zero (by omega)) rfl

private theorem branchWalkFrom_length {V : Type*} {G : SimpleGraph V} {r w : V}
    (B : BranchPath G r w) :
    ∀ (rem k : ℕ) (hk : k < B.len) (hsum : k + rem = B.len - 1),
      (branchWalkFrom B rem k hk hsum).length = rem
  | 0, _, _, _ => by simp [branchWalkFrom]
  | rem + 1, k, hk, hsum => by
    simp [branchWalkFrom, branchWalkFrom_length B rem (k + 1) (by omega) (by omega)]

private theorem BranchPath.length_toWalk {V : Type*} {G : SimpleGraph V} {r w : V}
    (B : BranchPath G r w) :
    B.toWalk.length = B.len - 1 := by
  simp [BranchPath.toWalk, branchWalkFrom_length]

private theorem branchWalkFrom_getVert {V : Type*} {G : SimpleGraph V} {r w : V}
    (B : BranchPath G r w) :
    ∀ (rem k : ℕ) (hk : k < B.len) (hsum : k + rem = B.len - 1) (i : ℕ) (hi : i ≤ rem),
      (branchWalkFrom B rem k hk hsum).getVert i = B.vert ⟨k + i, by omega⟩
  | 0, k, hk, _, i, hi => by
    have hi0 : i = 0 := by omega
    subst hi0
    simp [branchWalkFrom]
  | rem + 1, k, hk, hsum, i, hi => by
    cases i with
    | zero =>
      simp [branchWalkFrom]
    | succ i =>
      simp only [branchWalkFrom, SimpleGraph.Walk.getVert_cons_succ]
      rw [branchWalkFrom_getVert B rem (k + 1) (by omega) (by omega) i (by omega)]
      congr 1
      ext
      dsimp
      omega

private theorem BranchPath.getVert_toWalk {V : Type*} {G : SimpleGraph V} {r w : V}
    (B : BranchPath G r w) {i : ℕ} (hi : i < B.len) :
    B.toWalk.getVert i = B.vert ⟨i, hi⟩ := by
  have h2 := B.two_le_len
  simp only [BranchPath.toWalk, SimpleGraph.Walk.getVert_copy]
  rw [branchWalkFrom_getVert B (B.len - 1) 0 (by omega) (by omega) i (by omega)]
  congr 1
  ext
  dsimp
  omega

private theorem BranchPath.getVert_toWalk_injective {V : Type*} {G : SimpleGraph V} {r w : V}
    (B : BranchPath G r w) {i j : ℕ} (hi : i < B.len) (hj : j < B.len)
    (hEq : B.toWalk.getVert i = B.toWalk.getVert j) :
    i = j := by
  rw [B.getVert_toWalk hi, B.getVert_toWalk hj] at hEq
  have hv := congrArg Fin.val (B.injective hEq)
  dsimp at hv
  exact hv

/-- Any `BranchPath` embeds as an admitted linear graph in `G`. -/
theorem BranchPath.admitsLinearGraph {V : Type*} {G : SimpleGraph V} {r w : V}
    (B : BranchPath G r w) :
    AdmitsLinearGraph G B.vert := by
  rw [admitsLinearGraph_iff]
  exact ⟨B.injective, fun i hi ↦ B.adj i.val i.isLt hi,
    fun i h1 h2 ↦ B.interior_ncard i.val i.isLt h1 h2⟩

/-- Any suffix of a `BranchPath` starting at index `idx < B.len` embeds as an admitted linear
graph in `G`. -/
theorem BranchPath.admitsLinearGraph_tail {V : Type*} {G : SimpleGraph V} {r w : V}
    (B : BranchPath G r w) (idx : ℕ) (hidx : idx < B.len) :
    AdmitsLinearGraph G (fun j : Fin (B.len - idx) ↦ B.vert ⟨idx + j.val, by omega⟩) := by
  rw [admitsLinearGraph_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro j₁ j₂ hEq
    have hv := congrArg Fin.val (B.injective hEq)
    dsimp at hv
    exact Fin.ext (by omega)
  · intro j hj
    have hadj := B.adj (idx + j.val) (by omega) (by omega)
    have hidx' : (⟨(idx + j.val) + 1, by omega⟩ : Fin B.len) =
        ⟨idx + (⟨j.val + 1, hj⟩ : Fin (B.len - idx)).val, by omega⟩ := by
      ext
      dsimp
      omega
    rwa [hidx'] at hadj
  · intro j hj1 hj2
    exact B.interior_ncard (idx + j.val) (by omega) (by omega) (by omega)

/-- When `B.endPt` is not a branch vertex, every vertex of `B` after `r` has degree at most `2`
in `G`. -/
theorem BranchPath.ncard_vert_le_two {V : Type*} {G : SimpleGraph V} {r w : V}
    (B : BranchPath G r w) (hend : ¬ G.IsBranchVertex B.endPt)
    (i : Fin B.len) (hi : 0 < i.val) :
    (G.neighborSet (B.vert i)).ncard ≤ 2 := by
  have h2 := B.two_le_len
  by_cases hlast : i.val + 1 < B.len
  · exact le_of_eq (B.interior_ncard i.val i.isLt hi hlast)
  · have hidx : i = ⟨B.len - 1, by omega⟩ := by
      ext
      dsimp
      omega
    have hvert : B.vert i = B.endPt := by
      rw [hidx]
      rfl
    rw [hvert]
    have hend_or := B.end_leaf_or_branching (by omega)
    dsimp only [BranchPath.endPt] at hend_or ⊢
    rcases hend_or with h1 | hbr
    · omega
    · exact False.elim (hend hbr)

/-! ### 3. Two-cycle / golden-branch existence on branching subsets -/

private noncomputable def branchCycleWalk {V : Type*} {G : SimpleGraph V}
    {w : V → V} (B : ∀ u : V, BranchPath G u (w u))
    {u : ℕ → V} (hu_step : ∀ k : ℕ, u (k + 1) = (B (u k)).endPt) :
    ∀ k : ℕ, G.Walk (u 0) (u k)
  | 0 => SimpleGraph.Walk.nil
  | k + 1 =>
    (branchCycleWalk B hu_step k).append ((B (u k)).toWalk.copy rfl (hu_step k).symm)

private theorem branchCycleWalk_length_ge {V : Type*} {G : SimpleGraph V}
    {w : V → V} (B : ∀ u : V, BranchPath G u (w u))
    {u : ℕ → V} (hu_step : ∀ k : ℕ, u (k + 1) = (B (u k)).endPt) :
    ∀ k : ℕ, k ≤ (branchCycleWalk B hu_step k).length
  | 0 => le_rfl
  | k + 1 => by
    simp only [branchCycleWalk, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_copy,
      BranchPath.length_toWalk]
    have ih := branchCycleWalk_length_ge B hu_step k
    have h2 := (B (u k)).two_le_len
    omega

private theorem branchCycleWalk_getVert_no_backtrack {V : Type*} {G : SimpleGraph V}
    {w : V → V} (B : ∀ u : V, BranchPath G u (w u))
    {u : ℕ → V} (hu_step : ∀ k : ℕ, u (k + 1) = (B (u k)).endPt) :
    ∀ (k m : ℕ) (_hm : m + 2 ≤ (branchCycleWalk B hu_step k).length),
      (branchCycleWalk B hu_step k).getVert m =
        (branchCycleWalk B hu_step k).getVert (m + 2) →
      ∃ j < k, (B (u j)).penultimate = w (u (j + 1))
  | 0, m, hm, _ => by
    simp [branchCycleWalk] at hm
  | k + 1, m, hm, hback => by
    set P := branchCycleWalk B hu_step k
    set Q : G.Walk (u k) (u (k + 1)) := (B (u k)).toWalk.copy rfl (hu_step k).symm
    have hQ_len : Q.length = (B (u k)).len - 1 := by
      simp [Q, BranchPath.length_toWalk]
    have h2_k := (B (u k)).two_le_len
    have hm_pq : m + 2 ≤ P.length + Q.length := by
      simpa [branchCycleWalk, P, Q, SimpleGraph.Walk.length_append] using hm
    change (P.append Q).getVert m = (P.append Q).getVert (m + 2) at hback
    by_cases hcase1 : m + 2 ≤ P.length
    · have hg0 : (P.append Q).getVert m = P.getVert m := by
        rw [SimpleGraph.Walk.getVert_append, ite_eq_left]
        omega
      have hg2 : (P.append Q).getVert (m + 2) = P.getVert (m + 2) := by
        rw [SimpleGraph.Walk.getVert_append]
        split_ifs with hlt
        · rfl
        · have heq_len : m + 2 = P.length := by omega
          simp [heq_len, Q]
      rw [hg0, hg2] at hback
      obtain ⟨j, hj_lt, hj_eq⟩ := branchCycleWalk_getVert_no_backtrack B hu_step k m hcase1 hback
      exact ⟨j, by omega, hj_eq⟩
    · by_cases hcase2 : P.length ≤ m
      · have hg0 : (P.append Q).getVert m = Q.getVert (m - P.length) := by
          rw [SimpleGraph.Walk.getVert_append, ite_eq_right]
          omega
        have hg2 : (P.append Q).getVert (m + 2) = Q.getVert (m + 2 - P.length) := by
          rw [SimpleGraph.Walk.getVert_append, ite_eq_right]
          omega
        rw [hg0, hg2] at hback
        simp only [Q, SimpleGraph.Walk.getVert_copy] at hback
        have hinj := (B (u k)).getVert_toWalk_injective
          (i := m - P.length) (j := m + 2 - P.length) (by omega) (by omega) hback
        omega
      · have hm_eq : m + 1 = P.length := by omega
        have hk_pos : 1 ≤ k := by
          by_contra hk0
          have hk_eq0 : k = 0 := by omega
          subst hk_eq0
          simp [P, branchCycleWalk] at hm_eq
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have hg0 : (P.append Q).getVert m = P.getVert (P.length - 1) := by
          rw [SimpleGraph.Walk.getVert_append, ite_eq_left]
          · congr 1
            omega
          · omega
        have hg2 : (P.append Q).getVert (m + 2) = Q.getVert 1 := by
          rw [SimpleGraph.Walk.getVert_append, ite_eq_right]
          · congr 1
            omega
          · omega
        rw [hg0, hg2] at hback
        have hQ1 : Q.getVert 1 = w (u (j + 1)) := by
          simp only [Q, SimpleGraph.Walk.getVert_copy]
          rw [(B (u (j + 1))).getVert_toWalk (by omega)]
          exact (B (u (j + 1))).vert_one (by omega)
        set P' := branchCycleWalk B hu_step j
        set Q' : G.Walk (u j) (u (j + 1)) := (B (u j)).toWalk.copy rfl (hu_step j).symm
        have hQ'_len : Q'.length = (B (u j)).len - 1 := by
          simp [Q', BranchPath.length_toWalk]
        have h2_j := (B (u j)).two_le_len
        have hP_len : P.length = P'.length + Q'.length := by
          simp [P, P', Q', branchCycleWalk, SimpleGraph.Walk.length_append]
        have hP_last : P.getVert (P.length - 1) = (B (u j)).penultimate := by
          change (P'.append Q').getVert (P.length - 1) = (B (u j)).penultimate
          rw [SimpleGraph.Walk.getVert_append, ite_eq_right]
          · simp only [Q', SimpleGraph.Walk.getVert_copy]
            have hsub : P.length - 1 - P'.length = (B (u j)).len - 2 := by omega
            rw [hsub, (B (u j)).getVert_toWalk (by omega)]
            rfl
          · omega
        rw [hP_last, hQ1] at hback
        exact ⟨j, by omega, hback⟩

private theorem closedWalk_exists_backtrack {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) {v₀ : V} (W : G.Walk v₀ v₀) (hlen : 2 ≤ W.length) :
    ∃ m : ℕ, m + 2 ≤ W.length ∧ W.getVert m = W.getVert (m + 2) := by
  classical
  let S := Finset.range (W.length + 1)
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨m, hm_mem, hm_max⟩ :=
    Finset.exists_max_image S (fun i ↦ G.dist v₀ (W.getVert i)) hS_ne
  have hm_le : m ≤ W.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_mem)
  have hd0 : G.dist v₀ (W.getVert 0) = 0 := by simp
  have hdL : G.dist v₀ (W.getVert W.length) = 0 := by simp
  have hd1 : G.dist v₀ (W.getVert 1) = 1 := by
    have hadj01 : G.Adj v₀ (W.getVert 1) := by
      simpa using W.adj_getVert_succ (i := 0) (by omega)
    exact G.dist_eq_one_iff_adj.mpr hadj01
  have h1_le_m : 1 ≤ G.dist v₀ (W.getVert m) := by
    rw [← hd1]
    exact hm_max 1 (Finset.mem_range.mpr (by omega))
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_eq0 : m = 0 := by omega
    subst hm_eq0
    omega
  have hm_lt : m < W.length := by
    by_contra hm_ge
    have hm_eqL : m = W.length := by omega
    subst hm_eqL
    omega
  set x₁ := W.getVert (m - 1)
  set y := W.getVert m
  set x₂ := W.getVert (m + 1)
  have hadj1 : G.Adj x₁ y := by
    have ha := W.adj_getVert_succ (i := m - 1) (by omega)
    have hidx : m - 1 + 1 = m := by omega
    rwa [hidx] at ha
  have hadj2 : G.Adj y x₂ := W.adj_getVert_succ hm_lt
  have hd_x1 : G.dist v₀ x₁ + 1 = G.dist v₀ y := by
    rcases hG.dist_eq_dist_add_one_of_adj v₀ hadj1.symm with h1 | h2
    · exact h1.symm
    · have hle : G.dist v₀ x₁ ≤ G.dist v₀ y :=
        hm_max (m - 1) (Finset.mem_range.mpr (by omega))
      omega
  have hd_x2 : G.dist v₀ x₂ + 1 = G.dist v₀ y := by
    rcases hG.dist_eq_dist_add_one_of_adj v₀ hadj2 with h1 | h2
    · exact h1.symm
    · have hle : G.dist v₀ x₂ ≤ G.dist v₀ y :=
        hm_max (m + 1) (Finset.mem_range.mpr (by omega))
      omega
  obtain ⟨p₁, hp₁, hlen₁⟩ := hG.connected.exists_path_of_dist v₀ x₁
  obtain ⟨p₂, hp₂, hlen₂⟩ := hG.connected.exists_path_of_dist v₀ x₂
  have hy_not_p1 : y ∉ p₁.support := by
    intro hmem
    have hle := G.dist_le (p₁.takeUntil y hmem)
    have hlen_le := SimpleGraph.Walk.length_takeUntil_le_length p₁ hmem
    omega
  have hy_not_p2 : y ∉ p₂.support := by
    intro hmem
    have hle := G.dist_le (p₂.takeUntil y hmem)
    have hlen_le := SimpleGraph.Walk.length_takeUntil_le_length p₂ hmem
    omega
  let q₁ : G.Walk v₀ y := p₁.concat hadj1
  let q₂ : G.Walk v₀ y := p₂.concat hadj2.symm
  have hq₁ : q₁.IsPath := hp₁.concat hy_not_p1 hadj1
  have hq₂ : q₂.IsPath := hp₂.concat hy_not_p2 hadj2.symm
  have heq_path : (⟨q₁, hq₁⟩ : G.Path v₀ y) = ⟨q₂, hq₂⟩ :=
    hG.isAcyclic.subsingleton_path v₀ y |>.elim _ _
  have hwalk_eq : q₁ = q₂ := Subtype.mk.inj heq_path
  have hpen := congrArg SimpleGraph.Walk.penultimate hwalk_eq
  simp only [q₁, q₂, SimpleGraph.Walk.penultimate_concat] at hpen
  refine ⟨m - 1, by omega, ?_⟩
  have hidx2 : m - 1 + 2 = m + 1 := by omega
  rw [hidx2]
  exact hpen

private theorem BranchPath.reverse_endPt {V : Type*} {G : SimpleGraph V} {r w : V}
    (hr : G.IsBranchVertex r) (B : BranchPath G r w) (hend : G.IsBranchVertex B.endPt) :
    (B.reverse hr hend).endPt = r := by
  have h2 := B.two_le_len
  dsimp [BranchPath.endPt, BranchPath.reverse]
  have hrev : Fin.rev (⟨B.len - 1, by omega⟩ : Fin B.len) = ⟨0, by omega⟩ := by
    ext
    simp [Fin.val_rev]
    omega
  rw [hrev, B.vert_zero (by omega)]

private theorem BranchPath.reverse_penultimate {V : Type*} {G : SimpleGraph V} {r w : V}
    (hr : G.IsBranchVertex r) (B : BranchPath G r w) (hend : G.IsBranchVertex B.endPt) :
    (B.reverse hr hend).penultimate = w := by
  have h2 := B.two_le_len
  dsimp [BranchPath.penultimate, BranchPath.reverse]
  have hrev : Fin.rev (⟨B.len - 2, by omega⟩ : Fin B.len) = ⟨1, by omega⟩ := by
    ext
    simp [Fin.val_rev]
    omega
  rw [hrev, B.vert_one (by omega)]

private theorem BranchPath.unique_of_eq {V : Type*} {G : SimpleGraph V}
    {r₁ w₁ r₂ w₂ : V} (hr : r₁ = r₂) (hw : w₁ = w₂)
    (B₁ : BranchPath G r₁ w₁) (B₂ : BranchPath G r₂ w₂) :
    B₁.endPt = B₂.endPt ∧ B₁.penultimate = B₂.penultimate := by
  subst hr
  subst hw
  obtain ⟨hlen, hvert⟩ := BranchPath.unique B₁ B₂
  have h2_1 := B₁.two_le_len
  have h2_2 := B₂.two_le_len
  refine ⟨?_, ?_⟩
  · dsimp [BranchPath.endPt]
    rw [hvert ⟨B₁.len - 1, by omega⟩]
    congr 1
    ext
    dsimp
    omega
  · dsimp [BranchPath.penultimate]
    rw [hvert ⟨B₁.len - 2, by omega⟩]
    congr 1
    ext
    dsimp
    omega

private theorem BranchPath.golden_of_penultimate_eq {V : Type*} {G : SimpleGraph V}
    {w : V → V} (B : ∀ u : V, BranchPath G u (w u))
    {x y : V} (hx : G.IsBranchVertex x) (hy : G.IsBranchVertex y)
    (hend_x : (B x).endPt = y) (hpen_x : (B x).penultimate = w y) :
    (B y).endPt = x ∧ (B y).penultimate = w x := by
  have hend_bx : G.IsBranchVertex (B x).endPt := by rwa [hend_x]
  let Brev := (B x).reverse hx hend_bx
  obtain ⟨hend_eq, hpen_eq⟩ := BranchPath.unique_of_eq hend_x hpen_x Brev (B y)
  exact ⟨hend_eq.symm.trans ((B x).reverse_endPt hx hend_bx),
    hpen_eq.symm.trans ((B x).reverse_penultimate hx hend_bx)⟩

/-- Given a nonempty finite set `U` of branch vertices in a tree `G` and one outgoing
`BranchPath` from every `u ∈ U`, either some branch terminates outside `U` or two distinct
vertices `u, v ∈ U` traverse the exact same branch in opposite directions ("golden branch"). -/
theorem exists_branch_endpoint_not_mem_or_golden_branch {V : Type*}
    {G : SimpleGraph V} (hG : G.IsTree) (U : Finset V) (hne : U.Nonempty)
    (hU_br : ∀ u ∈ U, G.IsBranchVertex u)
    (w : V → V) (B : ∀ u : V, BranchPath G u (w u)) :
    (∃ u ∈ U, (B u).endPt ∉ U) ∨
      (∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧
        (B u).endPt = v ∧ (B v).endPt = u ∧
        (B u).penultimate = w v ∧ (B v).penultimate = w u) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hend_in, hno_golden⟩ := hnot
  let f : U → U := fun x ↦ ⟨(B x.1).endPt, hend_in x.1 x.2⟩
  let u₀ : U := ⟨hne.choose, hne.choose_spec⟩
  let g : Fin (U.card + 1) → U := fun k ↦ f^[k.val] u₀
  obtain ⟨i, j, hij_ne, hij_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
  have hval_ne : i.val ≠ j.val := fun h ↦ hij_ne (Fin.ext h)
  wlog hlt : i.val < j.val with H
  · exact H hG U hne hU_br w B hend_in hno_golden j i hij_ne.symm hij_eq.symm
      (Ne.symm hval_ne) (by omega)
  let p := j.val - i.val
  have hp_pos : 1 ≤ p := by omega
  let c₀ : U := f^[i.val] u₀
  let c : ℕ → U := fun k ↦ f^[k] c₀
  let u : ℕ → V := fun k ↦ (c k).1
  have hu_mem : ∀ k : ℕ, u k ∈ U := fun k ↦ (c k).2
  have hu_step : ∀ k : ℕ, u (k + 1) = (B (u k)).endPt :=
    fun k ↦ congrArg Subtype.val (Function.iterate_succ_apply' f k c₀)
  have hu_period : u p = u 0 := by
    dsimp [u, c, c₀]
    rw [← Function.iterate_add_apply, show p + i.val = j.val by omega]
    exact congrArg Subtype.val hij_eq.symm
  have hu_ne_succ : ∀ k : ℕ, u (k + 1) ≠ u k := by
    intro k
    rw [hu_step k]
    exact (B (u k)).endPt_ne_start
  have hp_ge2 : 2 ≤ p := by
    by_contra hp1
    have hp_eq1 : p = 1 := by omega
    rw [hp_eq1] at hu_period
    exact hu_ne_succ 0 hu_period
  let W : G.Walk (u 0) (u 0) := (branchCycleWalk B hu_step p).copy rfl hu_period
  have hW_len : 2 ≤ W.length := by
    have hlen := branchCycleWalk_length_ge B hu_step p
    simp only [W, SimpleGraph.Walk.length_copy]
    omega
  obtain ⟨m, hm_len, hback⟩ := closedWalk_exists_backtrack hG W hW_len
  simp only [W, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.getVert_copy] at hm_len hback
  obtain ⟨k, _, hpen⟩ := branchCycleWalk_getVert_no_backtrack B hu_step p m hm_len hback
  have hxk_U : u k ∈ U := hu_mem k
  have hyk_U : u (k + 1) ∈ U := hu_mem (k + 1)
  obtain ⟨hend_y, hpen_y⟩ := BranchPath.golden_of_penultimate_eq B
    (hU_br (u k) hxk_U) (hU_br (u (k + 1)) hyk_U) (hu_step k).symm hpen
  exact hno_golden (u k) hxk_U (u (k + 1)) hyk_U (hu_ne_succ k).symm
    (hu_step k).symm hend_y hpen hpen_y

/-! ### 4. Vertex coverage by branches from branching agents -/

/-- In a finite tree `G` containing at least one branch vertex `r₀`, every non-branching vertex
`x` lies on the canonical maximal `BranchPath` starting from some branch vertex `r`. -/
theorem exists_branch_mem_of_not_branching {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsTree) {r₀ : V} (hr₀ : G.IsBranchVertex r₀)
    {x : V} (hx : ¬ G.IsBranchVertex x) :
    ∃ (r w : V) (hadj : G.Adj r w) (i : Fin (branchPath hG hadj).len),
      G.IsBranchVertex r ∧ (branchPath hG hadj).vert i = x := by
  classical
  obtain ⟨p, hp⟩ := hG.connected.exists_isPath x r₀
  let S := (Finset.range (p.length + 1)).filter fun k ↦ G.IsBranchVertex (p.getVert k)
  have hS_ne : S.Nonempty := by
    refine ⟨p.length, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
    simpa using hr₀
  let k := S.min' hS_ne
  have hk_mem : k ∈ S := Finset.min'_mem S hS_ne
  have hk_le : k ≤ p.length := Nat.lt_succ_iff.mp
    (Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1)
  have hk_br : G.IsBranchVertex (p.getVert k) := (Finset.mem_filter.mp hk_mem).2
  have hk_min : ∀ j < k, ¬ G.IsBranchVertex (p.getVert j) := by
    intro j hj hbr
    have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hbr⟩
    have hle := Finset.min'_le S j hj_mem
    omega
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq0 : k = 0 := by omega
    rw [hk_eq0, p.getVert_zero] at hk_br
    exact hx hk_br
  have hint_deg : ∀ j : ℕ, 0 < j → j < k → (G.neighborSet (p.getVert j)).ncard = 2 := by
    intro j hj0 hjk
    have hnot_br := hk_min j hjk
    rw [isBranchVertex_iff_ncard] at hnot_br
    have hadj_prev : G.Adj (p.getVert j) (p.getVert (j - 1)) := by
      have ha := (p.adj_getVert_succ (i := j - 1) (by omega)).symm
      have hidx : j - 1 + 1 = j := by omega
      rwa [hidx] at ha
    have hadj_next : G.Adj (p.getVert j) (p.getVert (j + 1)) :=
      p.adj_getVert_succ (by omega)
    have hne_pn : p.getVert (j - 1) ≠ p.getVert (j + 1) := by
      intro hEq
      have h1 : j - 1 ≤ p.length := by omega
      have h2 : j + 1 ≤ p.length := by omega
      have hv := hp.getVert_injOn h1 h2 hEq
      omega
    have hsub : ({p.getVert (j - 1), p.getVert (j + 1)} : Set V) ⊆
        G.neighborSet (p.getVert j) := by
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact hadj_prev
      · exact hadj_next
    have hcard_le := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_pair hne_pn] at hcard_le
    omega
  let r := p.getVert k
  let w := p.getVert (k - 1)
  have hadj : G.Adj r w := by
    have ha := (p.adj_getVert_succ (i := k - 1) (by omega)).symm
    have hidx : k - 1 + 1 = k := by omega
    rwa [hidx] at ha
  let B := branchPath hG hadj
  have h2_B := B.two_le_len
  have hwalk_eq : ∀ (j : ℕ) (hjk : j ≤ k),
      ∃ hj_lt : j < B.len, B.vert ⟨j, hj_lt⟩ = p.getVert (k - j) := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hjk
      cases j with
      | zero =>
        refine ⟨by omega, ?_⟩
        rw [B.vert_zero (by omega)]
        simp [r]
      | succ j =>
        cases j with
        | zero =>
          refine ⟨by omega, ?_⟩
          rw [B.vert_one (by omega)]
        | succ m =>
          obtain ⟨hm1_lt, hm1_eq⟩ := ih (m + 1) (by omega) (by omega)
          obtain ⟨hm_lt, hm_eq⟩ := ih m (by omega) (by omega)
          have hdeg_m1 : (G.neighborSet (B.vert ⟨m + 1, hm1_lt⟩)).ncard = 2 := by
            rw [hm1_eq]
            exact hint_deg (k - (m + 1)) (by omega) (by omega)
          have hm2_lt : m + 2 < B.len := by
            by_contra hm2_ge
            have hlast : m + 1 = B.len - 1 := by omega
            have hidx_last : (⟨m + 1, hm1_lt⟩ : Fin B.len) = ⟨B.len - 1, by omega⟩ := by
              ext
              dsimp
              exact hlast
            rw [hidx_last] at hdeg_m1
            rcases B.end_leaf_or_branching (by omega) with h1 | hbr
            · omega
            · rw [isBranchVertex_iff_ncard] at hbr
              omega
          refine ⟨hm2_lt, ?_⟩
          obtain ⟨z, ⟨_, _⟩, hz_uniq⟩ := exists_unique_other_adj_of_ncard_eq_two G hdeg_m1
            (B.adj m hm_lt hm1_lt).symm
          have hadj_b : G.Adj (B.vert ⟨m + 1, hm1_lt⟩) (B.vert ⟨m + 2, hm2_lt⟩) :=
            B.adj (m + 1) hm1_lt hm2_lt
          have hne_b : B.vert ⟨m + 2, hm2_lt⟩ ≠ B.vert ⟨m, hm_lt⟩ := by
            intro hEq
            have hv := congrArg Fin.val (B.injective hEq)
            dsimp at hv
            omega
          have hadj_p : G.Adj (B.vert ⟨m + 1, hm1_lt⟩) (p.getVert (k - (m + 2))) := by
            rw [hm1_eq]
            have ha := (p.adj_getVert_succ (i := k - (m + 2)) (by omega)).symm
            have hidx : k - (m + 2) + 1 = k - (m + 1) := by omega
            rwa [hidx] at ha
          have hne_p : p.getVert (k - (m + 2)) ≠ B.vert ⟨m, hm_lt⟩ := by
            rw [hm_eq]
            intro hEq
            have h1 : k - (m + 2) ≤ p.length := by omega
            have h2 : k - m ≤ p.length := by omega
            have hv := hp.getVert_injOn h1 h2 hEq
            omega
          exact (hz_uniq _ ⟨hadj_b, hne_b⟩).trans (hz_uniq _ ⟨hadj_p, hne_p⟩).symm
  obtain ⟨hk_lt, hk_eq⟩ := hwalk_eq k le_rfl
  refine ⟨r, w, hadj, ⟨k, hk_lt⟩, hk_br, ?_⟩
  simpa [B] using hk_eq

end Papers.arxiv_2306_03243
