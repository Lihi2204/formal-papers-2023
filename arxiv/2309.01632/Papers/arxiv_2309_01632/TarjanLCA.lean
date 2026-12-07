module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Hoppe, Michael T. Schaub,
   "Representing Edge Flows on Graphs via Sparse Cell Complexes", arXiv:2309.01632,
   https://arxiv.org/abs/2309.01632. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01632.SpanningTreeAlgorithms

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Formalized Implementation and Verification of Algorithm 5 (`evaluate_tree` & Tarjan LCA)

This module formalizes **Algorithm 5 (`alg:eval-tree`, `main.tex:825-833`)** and Tarjan's offline
lowest common ancestor algorithm (`main.tex:826, 987-988`) from Josef Hoppe and Michael T. Schaub,
*Representing Edge Flows on Graphs via Sparse Cell Complexes* (`arXiv:2309.01632`):

- `Papers.arxiv_2309_01632.buildChildren`, `buildQueryAdj`, `tarjanFind`, `tarjanDFS`,
  `tarjanOfflineLCAAlg`: executable Tarjan offline LCA backed by
  `Cslib.DataStructure.DisjointSet.UnionFind`, proved to compute exact `treeLCA hT r u v` in
  `O((n + m) log n)` primitive steps (used by `evaluateTreeAlg` in `EvaluateTreeAlgorithm`).
-/

public section

namespace Papers.arxiv_2309_01632

open scoped BigOperators InnerProductSpace
open Cslib.Algorithms.Lean.Kruskal
open Cslib.DataStructure
open Cslib.DataStructure.DisjointSet

section TarjanOfflineLCA

/-- Build rooted tree child adjacency lists `Fin n → List (Fin n)` from BFS `parent` pointers
and root `r` in `n` steps. -/
@[expose] def buildChildren (n : ℕ) (parent : Fin n → Fin n) (r : Fin n) :
    Costed (Fin n → List (Fin n)) :=
  (List.finRange n).foldl (fun acc v ↦
    if v = r then ⟨acc.val, acc.steps + 1⟩
    else ⟨fun x ↦ if x = parent v then v :: acc.val x else acc.val x, acc.steps + 1⟩)
    ⟨fun _ ↦ [], 0⟩

private theorem buildChildren_foldl_steps (n : ℕ) (parent : Fin n → Fin n) (r : Fin n)
    (vs : List (Fin n)) (init : Costed (Fin n → List (Fin n))) :
    (vs.foldl (fun acc v ↦
      if v = r then ⟨acc.val, acc.steps + 1⟩
      else ⟨fun x ↦ if x = parent v then v :: acc.val x else acc.val x, acc.steps + 1⟩)
      init).steps = init.steps + vs.length := by
  induction vs generalizing init with
  | nil => simp
  | cons v vs ih =>
    simp only [List.foldl_cons, List.length_cons]
    split_ifs <;> rw [ih] <;> dsimp only <;> omega

theorem buildChildren_steps (n : ℕ) (parent : Fin n → Fin n) (r : Fin n) :
    (buildChildren n parent r).steps = n := by
  unfold buildChildren
  rw [buildChildren_foldl_steps, List.length_finRange, zero_add]

private theorem buildChildren_foldl_mem (n : ℕ) (parent : Fin n → Fin n) (r : Fin n)
    (vs : List (Fin n)) (init : Costed (Fin n → List (Fin n))) (u v : Fin n) :
    v ∈ (vs.foldl (fun acc w ↦
      if w = r then ⟨acc.val, acc.steps + 1⟩
      else ⟨fun x ↦ if x = parent w then w :: acc.val x else acc.val x, acc.steps + 1⟩)
      init).val u ↔ v ∈ init.val u ∨ (v ∈ vs ∧ v ≠ r ∧ parent v = u) := by
  induction vs generalizing init with
  | nil => simp
  | cons w vs ih =>
    simp only [List.foldl_cons, List.mem_cons]
    by_cases hwr : w = r
    · simp only [hwr, ↓reduceIte]
      rw [ih]
      constructor
      · rintro (h | ⟨hv, hne, hp⟩)
        · exact Or.inl h
        · exact Or.inr ⟨Or.inr hv, hne, hp⟩
      · rintro (h | ⟨hv, hne, hp⟩)
        · exact Or.inl h
        · rcases hv with rfl | hv
          · exact absurd rfl hne
          · exact Or.inr ⟨hv, hne, hp⟩
    · simp only [hwr, ↓reduceIte]
      rw [ih]
      dsimp only
      by_cases hup : u = parent w
      · simp only [hup, ↓reduceIte, List.mem_cons]
        constructor
        · rintro (h | ⟨hv, hne, hp⟩)
          · rcases h with rfl | h
            · exact Or.inr ⟨Or.inl rfl, hwr, rfl⟩
            · exact Or.inl h
          · exact Or.inr ⟨Or.inr hv, hne, hp⟩
        · rintro (h | ⟨hv, hne, hp⟩)
          · exact Or.inl (Or.inr h)
          · rcases hv with rfl | hv
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨hv, hne, hp⟩
      · simp only [hup, ↓reduceIte]
        constructor
        · rintro (h | ⟨hv, hne, hp⟩)
          · exact Or.inl h
          · exact Or.inr ⟨Or.inr hv, hne, hp⟩
        · rintro (h | ⟨hv, hne, hp⟩)
          · exact Or.inl h
          · rcases hv with rfl | hv
            · exact absurd hp.symm hup
            · exact Or.inr ⟨hv, hne, hp⟩

theorem mem_buildChildren_iff (n : ℕ) (parent : Fin n → Fin n) (r u v : Fin n) :
    v ∈ (buildChildren n parent r).val u ↔ v ≠ r ∧ parent v = u := by
  unfold buildChildren
  rw [buildChildren_foldl_mem]
  simp [List.mem_finRange]

private theorem buildChildren_foldl_nodup (n : ℕ) (parent : Fin n → Fin n) (r : Fin n)
    (vs : List (Fin n)) (hnd : vs.Nodup) (init : Costed (Fin n → List (Fin n)))
    (hinit : ∀ u, (init.val u).Nodup)
    (hdisj : ∀ u v, v ∈ vs → v ∉ init.val u) :
    ∀ u, ((vs.foldl (fun acc w ↦
      if w = r then ⟨acc.val, acc.steps + 1⟩
      else ⟨fun x ↦ if x = parent w then w :: acc.val x else acc.val x, acc.steps + 1⟩)
      init).val u).Nodup := by
  induction vs generalizing init with
  | nil =>
    intro u
    exact hinit u
  | cons w vs ih =>
    simp only [List.foldl_cons]
    have hnd' := (List.nodup_cons.mp hnd).2
    have hw_not : w ∉ vs := (List.nodup_cons.mp hnd).1
    split_ifs
    · exact ih hnd' _ hinit (fun u v hv ↦ hdisj u v (List.mem_cons_of_mem w hv))
    · refine ih hnd' _ (fun u ↦ ?_) (fun u v hv ↦ ?_)
      · dsimp only
        split_ifs
        · exact List.nodup_cons.mpr ⟨hdisj u w (List.mem_cons_self), hinit u⟩
        · exact hinit u
      · dsimp only
        split_ifs
        · rw [List.mem_cons]
          rintro (rfl | hm)
          · exact hw_not hv
          · exact hdisj u v (List.mem_cons_of_mem w hv) hm
        · exact hdisj u v (List.mem_cons_of_mem w hv)

theorem buildChildren_nodup (n : ℕ) (parent : Fin n → Fin n) (r u : Fin n) :
    ((buildChildren n parent r).val u).Nodup := by
  unfold buildChildren
  exact buildChildren_foldl_nodup n parent r (List.finRange n) (List.nodup_finRange n)
    ⟨fun _ ↦ [], 0⟩ (fun _ ↦ List.nodup_nil) (fun _ _ _ ↦ List.not_mem_nil) u

theorem mem_buildChildren_iff_adj {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    (parent : Fin n → Fin n) (r : Fin n)
    (hparent : ∀ v ≠ r, T.Adj (parent v) v ∧ treeDepth hT r (parent v) + 1 = treeDepth hT r v)
    (u v : Fin n) :
    v ∈ (buildChildren n parent r).val u ↔
      T.Adj u v ∧ treeDepth hT r u + 1 = treeDepth hT r v := by
  rw [mem_buildChildren_iff]
  constructor
  · rintro ⟨hvr, rfl⟩
    exact hparent v hvr
  · rintro ⟨huv, hdep⟩
    have hvr : v ≠ r := by
      rintro rfl
      rw [treeDepth_self] at hdep
      omega
    have hp := hparent v hvr
    refine ⟨hvr, ?_⟩
    exact (treeParent_unique_of_adj hT r v u (parent v) huv hp.1 (by omega) (by omega)).symm

/-- Build indexed query adjacency lists `Fin n → List (ℕ × Fin n)` for Tarjan's offline LCA. -/
@[expose] def buildQueryAdjAux {n : ℕ} :
    ℕ → List (Fin n × Fin n) → Costed (Fin n → List (ℕ × Fin n))
  | _, [] => ⟨fun _ ↦ [], 0⟩
  | idx, (u, v) :: qs =>
    let rest := buildQueryAdjAux (idx + 1) qs
    ⟨fun x ↦
      (if x = u then [(idx, v)] else []) ++
      (if x = v then [(idx, u)] else []) ++ rest.val x,
      rest.steps + 1⟩

/-- Build query adjacency lists indexed `0 .. qs.length - 1` in `qs.length` steps. -/
@[expose] def buildQueryAdj {n : ℕ} (qs : List (Fin n × Fin n)) :
    Costed (Fin n → List (ℕ × Fin n)) :=
  buildQueryAdjAux 0 qs

private theorem buildQueryAdjAux_steps {n : ℕ} (idx0 : ℕ) (qs : List (Fin n × Fin n)) :
    (buildQueryAdjAux idx0 qs).steps = qs.length := by
  induction qs generalizing idx0 with
  | nil => simp [buildQueryAdjAux]
  | cons q qs ih =>
    rcases q with ⟨u, v⟩
    simp only [buildQueryAdjAux, List.length_cons, ih (idx0 + 1)]

theorem buildQueryAdj_steps {n : ℕ} (qs : List (Fin n × Fin n)) :
    (buildQueryAdj qs).steps = qs.length :=
  buildQueryAdjAux_steps 0 qs

private theorem buildQueryAdjAux_sum_length_le {n : ℕ} (idx0 : ℕ) (qs : List (Fin n × Fin n)) :
    (∑ x : Fin n, ((buildQueryAdjAux idx0 qs).val x).length) ≤ 2 * qs.length := by
  induction qs generalizing idx0 with
  | nil => simp [buildQueryAdjAux]
  | cons q qs ih =>
    rcases q with ⟨u, v⟩
    simp only [buildQueryAdjAux, List.length_cons, List.length_append]
    have hterm : ∀ x : Fin n,
        ((if x = u then [(idx0, v)] else []).length +
         (if x = v then [(idx0, u)] else []).length +
         ((buildQueryAdjAux (idx0 + 1) qs).val x).length) =
        (if x = u then 1 else 0) + (if x = v then 1 else 0) +
          ((buildQueryAdjAux (idx0 + 1) qs).val x).length := by
      intro x
      split_ifs <;> simp
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have ih' := ih (idx0 + 1)
    omega

theorem buildQueryAdj_sum_length_le {n : ℕ} (qs : List (Fin n × Fin n)) :
    (∑ x : Fin n, ((buildQueryAdj qs).val x).length) ≤ 2 * qs.length :=
  buildQueryAdjAux_sum_length_le 0 qs

private theorem mem_buildQueryAdjAux_iff {n : ℕ} :
    ∀ (idx0 : ℕ) (qs : List (Fin n × Fin n)) (u w : Fin n) (idx : ℕ),
      (idx, w) ∈ (buildQueryAdjAux idx0 qs).val u ↔
        idx0 ≤ idx ∧ ∃ h : idx - idx0 < qs.length,
          qs[idx - idx0] = (u, w) ∨ qs[idx - idx0] = (w, u)
  | idx0, [], u, w, idx => by
    simp [buildQueryAdjAux]
  | idx0, (a, b) :: qs, u, w, idx => by
    simp only [buildQueryAdjAux, List.mem_append, List.length_cons]
    have ih := mem_buildQueryAdjAux_iff (idx0 + 1) qs u w idx
    constructor
    · rintro ((h1 | h2) | h3)
      · split_ifs at h1 with hua
        · simp only [List.mem_singleton, Prod.mk.injEq] at h1
          rcases h1 with ⟨rfl, rfl⟩
          refine ⟨le_rfl, by simp, Or.inl ?_⟩
          simp [hua]
        · simp at h1
      · split_ifs at h2 with hub
        · simp only [List.mem_singleton, Prod.mk.injEq] at h2
          rcases h2 with ⟨rfl, rfl⟩
          refine ⟨le_rfl, by simp, Or.inr ?_⟩
          simp [hub]
        · simp at h2
      · obtain ⟨hle, hlt, hmem⟩ := ih.mp h3
        have hk : idx - idx0 = (idx - (idx0 + 1)) + 1 := by omega
        refine ⟨by omega, by omega, ?_⟩
        simpa [hk] using hmem
    · rintro ⟨hle, hlt, hor⟩
      by_cases heq : idx = idx0
      · subst heq
        simp only [Nat.sub_self, List.getElem_cons_zero, Prod.mk.injEq] at hor
        rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (Or.inl (by simp))
        · exact Or.inl (Or.inr (by simp))
      · have hle' : idx0 + 1 ≤ idx := by omega
        have hk : idx - idx0 = (idx - (idx0 + 1)) + 1 := by omega
        simp only [hk, List.getElem_cons_succ] at hor
        exact Or.inr (ih.mpr ⟨hle', by omega, hor⟩)

theorem mem_buildQueryAdj_iff {n : ℕ} (qs : List (Fin n × Fin n)) (u w : Fin n) (idx : ℕ) :
    (idx, w) ∈ (buildQueryAdj qs).val u ↔
      ∃ h : idx < qs.length, qs[idx] = (u, w) ∨ qs[idx] = (w, u) := by
  unfold buildQueryAdj
  rw [mem_buildQueryAdjAux_iff]
  simp

/-- State maintained by Tarjan's offline LCA DFS (`main.tex:826, 988`). -/
structure TarjanState (n : ℕ) where
  /-- Disjoint-set forest tracking finished vertex subtrees. -/
  uf : UnionFind.State n
  /-- Subtree ancestor representative indexed by disjoint-set root. -/
  ancestor : Fin n → Fin n
  /-- Finished-subtree color (`true` once the node's DFS call finishes). -/
  color : Fin n → Bool
  /-- Recorded lowest common ancestor per query index. -/
  ans : ℕ → Fin n
  /-- Primitive execution step counter. -/
  steps : ℕ

/-- Path-compressing `find` on `TarjanState`, charging exact `findSteps`. -/
@[expose] def tarjanFind {n : ℕ} (st : TarjanState n) (x : Fin n) : TarjanState n × Fin n :=
  let c := UnionFind.compressWithSteps st.uf.uf ⟨x.1, Nat.lt_of_lt_of_eq x.2 st.uf.size_eq.symm⟩
  have hsz : c.1.size = n := (UnionFind.compressWithSteps_size _ _).trans st.uf.size_eq
  ({ st with
     uf := ⟨c.1, hsz, st.uf.numComp⟩
     steps := st.steps + c.2.2 },
   ⟨c.2.1.1, Nat.lt_of_lt_of_eq c.2.1.2 st.uf.size_eq⟩)

/-- Union `u` with child `c` in `st.uf` and set `ancestor[find(u)] := u`, charging exact
`UnionFind.step` + `compressWithSteps` steps. -/
@[expose] def tarjanUnionAndSetAncestor {n : ℕ} (st : TarjanState n) (u c : Fin n) :
    TarjanState n :=
  let sr := UnionFind.step st.uf (.union u c)
  let f := UnionFind.compressWithSteps sr.state.uf
    ⟨u.1, Nat.lt_of_lt_of_eq u.2 sr.state.size_eq.symm⟩
  have hsz : f.1.size = n := (UnionFind.compressWithSteps_size _ _).trans sr.state.size_eq
  let rep : Fin n := ⟨f.2.1.1, Nat.lt_of_lt_of_eq f.2.1.2 sr.state.size_eq⟩
  { st with
    uf := ⟨f.1, hsz, sr.state.numComp⟩
    ancestor := fun x ↦ if x = rep then u else st.ancestor x
    steps := st.steps + sr.trace + f.2.2 }

/-- Recursive Tarjan offline LCA DFS bounded by structural fuel `n`. -/
@[expose] def tarjanDFS {n : ℕ} (children : Fin n → List (Fin n))
    (queries : Fin n → List (ℕ × Fin n)) :
    ℕ → Fin n → TarjanState n → TarjanState n
  | 0, _, st => st
  | fuel + 1, u, st =>
    let st0 := { st with ancestor := fun x ↦ if x = u then u else st.ancestor x }
    let st1 := (children u).foldl (fun acc c ↦
      let acc' := tarjanDFS children queries fuel c acc
      tarjanUnionAndSetAncestor acc' u c) st0
    let st2 := { st1 with
      color := fun x ↦ if x = u then true else st1.color x
      steps := st1.steps + 1 }
    (queries u).foldl (fun acc q ↦
      if acc.color q.2 then
        let res := tarjanFind acc q.2
        { res.1 with
          ans := fun idx ↦ if idx = q.1 then res.1.ancestor res.2 else res.1.ans idx
          steps := res.1.steps + 1 }
      else
        { acc with steps := acc.steps + 1 }) st2

/-- Executable Tarjan offline LCA algorithm (`alg:eval-tree`, `main.tex:826, 988`): builds tree
children and query adjacency lists, runs `tarjanDFS` from root `r`, and returns the LCA array and
total primitive step count. -/
@[expose] def tarjanOfflineLCAAlg (n : ℕ) (parent : Fin n → Fin n) (r : Fin n)
    (qs : List (Fin n × Fin n)) : Costed (ℕ → Fin n) :=
  let chRes := buildChildren n parent r
  let qRes := buildQueryAdj qs
  let initSt : TarjanState n :=
    { uf := UnionFind.init n
      ancestor := id
      color := fun _ ↦ false
      ans := fun _ ↦ r
      steps := chRes.steps + qRes.steps }
  let finSt := tarjanDFS chRes.val qRes.val n r initSt
  ⟨finSt.ans, finSt.steps⟩

/-- Unfolding lemma for `tarjanDFS` at successor fuel. -/
theorem tarjanDFS_succ {n : ℕ} (children : Fin n → List (Fin n))
    (queries : Fin n → List (ℕ × Fin n)) (fuel : ℕ) (u : Fin n) (st : TarjanState n) :
    tarjanDFS children queries (fuel + 1) u st =
      let st0 := { st with ancestor := fun x ↦ if x = u then u else st.ancestor x }
      let st1 := (children u).foldl (fun acc c ↦
        let acc' := tarjanDFS children queries fuel c acc
        tarjanUnionAndSetAncestor acc' u c) st0
      let st2 := { st1 with
        color := fun x ↦ if x = u then true else st1.color x
        steps := st1.steps + 1 }
      (queries u).foldl (fun acc q ↦
        if acc.color q.2 then
          let res := tarjanFind acc q.2
          { res.1 with
            ans := fun idx ↦ if idx = q.1 then res.1.ancestor res.2 else res.1.ans idx
            steps := res.1.steps + 1 }
        else
          { acc with steps := acc.steps + 1 }) st2 := rfl

/-- Unfolding lemma for `tarjanOfflineLCAAlg`. -/
theorem tarjanOfflineLCAAlg_def (n : ℕ) (parent : Fin n → Fin n) (r : Fin n)
    (qs : List (Fin n × Fin n)) :
    tarjanOfflineLCAAlg n parent r qs =
      let chRes := buildChildren n parent r
      let qRes := buildQueryAdj qs
      let initSt : TarjanState n :=
        { uf := UnionFind.init n
          ancestor := id
          color := fun _ ↦ false
          ans := fun _ ↦ r
          steps := chRes.steps + qRes.steps }
      let finSt := tarjanDFS chRes.val qRes.val n r initSt
      ⟨finSt.ans, finSt.steps⟩ := rfl

theorem tarjanFind_validRank {n : ℕ} (st : TarjanState n) (x : Fin n)
    (hvr : UnionFind.ValidRank st.uf.uf) :
    UnionFind.ValidRank (tarjanFind st x).1.uf.uf :=
  UnionFind.ValidRank.compressWithSteps hvr ⟨x.1, Nat.lt_of_lt_of_eq x.2 st.uf.size_eq.symm⟩

private theorem tarjanFind_steps_le {n : ℕ} (st : TarjanState n) (x : Fin n)
    (hvr : UnionFind.ValidRank st.uf.uf) :
    (tarjanFind st x).1.steps ≤ st.steps + Nat.log 2 n + 1 := by
  unfold tarjanFind
  let x' : Fin st.uf.uf.size := ⟨x.1, Nat.lt_of_lt_of_eq x.2 st.uf.size_eq.symm⟩
  have hc := UnionFind.compressWithSteps_eq st.uf.uf x'
  have hle : (UnionFind.compressWithSteps st.uf.uf x').2.2 ≤ Nat.log 2 n + 1 := by
    have h0 := UnionFind.ValidRank.findSteps_le_log_add_one hvr x'
    have hlog : Nat.log 2 st.uf.uf.size = Nat.log 2 n := congrArg (Nat.log 2) st.uf.size_eq
    rw [← hlog]
    change (UnionFind.compressWithSteps st.uf.uf x').2.2 ≤ Nat.log 2 st.uf.uf.size + 1
    rw [hc]
    exact h0
  dsimp only [x'] at hle
  dsimp only
  omega

theorem tarjanFind_rootD {n : ℕ} (st : TarjanState n) (x : Fin n) (i : ℕ) :
    (tarjanFind st x).1.uf.uf.rootD i = st.uf.uf.rootD i :=
  UnionFind.rootD_compressWithSteps st.uf.uf _ i

theorem tarjanFind_snd_val {n : ℕ} (st : TarjanState n) (x : Fin n) :
    (tarjanFind st x).2.1 = st.uf.uf.rootD x.1 := by
  unfold tarjanFind
  have hc := UnionFind.compressWithSteps_eq st.uf.uf
    ⟨x.1, Nat.lt_of_lt_of_eq x.2 st.uf.size_eq.symm⟩
  dsimp only
  rw [hc]

private theorem ite_eq_right_of_ne {α β : Type*} {a b : α} [d : Decidable (a = b)]
    {t e e' : β} (h : a ≠ b) (he : e = e') : (@ite β (a = b) d t e) = e' := by
  cases d with
  | isTrue hab => exact absurd hab h
  | isFalse _ => exact he

private theorem tarjanUnionAndSetAncestor_eq_mk {n : ℕ} (st : TarjanState n) (u c : Fin n) :
    let sr := UnionFind.step st.uf (.union u c)
    let f := UnionFind.compressWithSteps sr.state.uf
      ⟨u.1, Nat.lt_of_lt_of_eq u.2 sr.state.size_eq.symm⟩
    tarjanUnionAndSetAncestor st u c =
      { st with
        uf := ⟨f.1, (UnionFind.compressWithSteps_size _ _).trans sr.state.size_eq,
          sr.state.numComp⟩
        ancestor := fun x ↦
          if x = ⟨f.2.1.1, Nat.lt_of_lt_of_eq f.2.1.2 sr.state.size_eq⟩ then u
          else st.ancestor x
        steps := st.steps + sr.trace + f.2.2 } := rfl

private theorem tarjanUnionAndSetAncestor_core {n : ℕ} (st : TarjanState n) (u c : Fin n)
    (hvr : UnionFind.ValidRank st.uf.uf)
    (sr : StepResult (UnionFind.State n) ℕ ((DisjointSet.spec n).Result (.union u c)))
    (hsr : sr = UnionFind.step st.uf (.union u c))
    (f : Batteries.UnionFind × Fin sr.state.uf.size × ℕ)
    (hf : f = UnionFind.compressWithSteps sr.state.uf
      ⟨u.1, Nat.lt_of_lt_of_eq u.2 sr.state.size_eq.symm⟩) :
    let res : TarjanState n :=
      { st with
        uf := ⟨f.1, (hf ▸ UnionFind.compressWithSteps_size _ _).trans sr.state.size_eq,
          sr.state.numComp⟩
        ancestor := fun x ↦
          if x = ⟨f.2.1.1, Nat.lt_of_lt_of_eq f.2.1.2 sr.state.size_eq⟩ then u
          else st.ancestor x
        steps := st.steps + sr.trace + f.2.2 }
    UnionFind.ValidRank res.uf.uf ∧
    res.steps ≤ st.steps + 3 * Nat.log 2 n + 4 ∧
    (∀ i : Fin n, res.uf.uf.Equiv i.1 u.1 ↔
      st.uf.uf.Equiv i.1 u.1 ∨ st.uf.uf.Equiv i.1 c.1) ∧
    (∀ i : ℕ, ¬ st.uf.uf.Equiv i u.1 → ¬ st.uf.uf.Equiv i c.1 →
      res.uf.uf.rootD i = st.uf.uf.rootD i) ∧
    (∀ x : Fin n, res.uf.uf.Equiv x.1 u.1 →
      res.ancestor ⟨res.uf.uf.rootD x.1,
        Nat.lt_of_lt_of_eq (Batteries.UnionFind.rootD_lt.mpr
          (Nat.lt_of_lt_of_eq x.2 res.uf.size_eq.symm)) res.uf.size_eq⟩ = u) ∧
    (∀ x : Fin n, ¬ st.uf.uf.Equiv x.1 u.1 → ¬ st.uf.uf.Equiv x.1 c.1 →
      res.ancestor ⟨res.uf.uf.rootD x.1,
        Nat.lt_of_lt_of_eq (Batteries.UnionFind.rootD_lt.mpr
          (Nat.lt_of_lt_of_eq x.2 res.uf.size_eq.symm)) res.uf.size_eq⟩ =
      st.ancestor ⟨st.uf.uf.rootD x.1,
        Nat.lt_of_lt_of_eq (Batteries.UnionFind.rootD_lt.mpr
          (Nat.lt_of_lt_of_eq x.2 st.uf.size_eq.symm)) st.uf.size_eq⟩) ∧
    res.color = st.color ∧
    res.ans = st.ans := by
  classical
  dsimp only
  let x' : Fin st.uf.uf.size := ⟨u.1, Nat.lt_of_lt_of_eq u.2 st.uf.size_eq.symm⟩
  let c₁ := UnionFind.compressWithSteps st.uf.uf x'
  have hsz₁ : c₁.1.size = n := (UnionFind.compressWithSteps_size _ _).trans st.uf.size_eq
  let y' : Fin c₁.1.size := ⟨c.1, Nat.lt_of_lt_of_eq c.2 hsz₁.symm⟩
  let c₂ := UnionFind.compressWithSteps c₁.1 y'
  have hsz₂ : c₂.1.size = n := (UnionFind.compressWithSteps_size _ _).trans hsz₁
  have hc₁_eq := UnionFind.compressWithSteps_eq st.uf.uf x'
  have hc₂_eq := UnionFind.compressWithSteps_eq c₁.1 y'
  have hvr₁ : UnionFind.ValidRank c₁.1 := UnionFind.ValidRank.compressWithSteps hvr x'
  have hvr₂ : UnionFind.ValidRank c₂.1 := UnionFind.ValidRank.compressWithSteps hvr₁ y'
  let rx : Fin c₂.1.size := ⟨c₁.2.1.1,
    Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq c₁.2.1.2
      (UnionFind.compressWithSteps_size st.uf.uf x').symm)
      (UnionFind.compressWithSteps_size c₁.1 y').symm⟩
  let ry : Fin c₂.1.size := ⟨c₂.2.1.1,
    Nat.lt_of_lt_of_eq c₂.2.1.2 (UnionFind.compressWithSteps_size c₁.1 y').symm⟩
  have hrx_val : rx.1 = st.uf.uf.rootD u.1 := by
    change (UnionFind.compressWithSteps st.uf.uf x').2.1.1 = st.uf.uf.rootD u.1
    rw [hc₁_eq]
  have hry_val : ry.1 = st.uf.uf.rootD c.1 := by
    change (UnionFind.compressWithSteps c₁.1 y').2.1.1 = st.uf.uf.rootD c.1
    rw [hc₂_eq]
    exact UnionFind.rootD_compressWithSteps st.uf.uf x' c.1
  have hc₂_rootD : ∀ i, c₂.1.rootD i = st.uf.uf.rootD i := fun i ↦
    (UnionFind.rootD_compressWithSteps c₁.1 y' i).trans
      (UnionFind.rootD_compressWithSteps st.uf.uf x' i)
  have hrxroot : c₂.1.parent rx.1 = rx.1 := by
    rw [← Batteries.UnionFind.rootD_eq_self, hc₂_rootD, hrx_val, Batteries.UnionFind.rootD_rootD]
  have hryroot : c₂.1.parent ry.1 = ry.1 := by
    rw [← Batteries.UnionFind.rootD_eq_self, hc₂_rootD, hry_val, Batteries.UnionFind.rootD_rootD]
  have hsr_uf : sr.state.uf = c₂.1.link rx ry hryroot := by
    rw [hsr]; rfl
  have hvr_sr : UnionFind.ValidRank sr.state.uf := by
    rw [hsr_uf]
    exact UnionFind.ValidRank.link hvr₂ hrxroot hryroot
  have hvr_f : UnionFind.ValidRank f.1 := by
    rw [hf]
    exact UnionFind.ValidRank.compressWithSteps hvr_sr _
  have hc₁_steps : c₁.2.2 ≤ Nat.log 2 n + 1 := by
    change (UnionFind.compressWithSteps st.uf.uf x').2.2 ≤ Nat.log 2 n + 1
    rw [hc₁_eq]
    simpa [st.uf.size_eq] using UnionFind.ValidRank.findSteps_le_log_add_one hvr x'
  have hc₂_steps : c₂.2.2 ≤ Nat.log 2 n + 1 := by
    change (UnionFind.compressWithSteps c₁.1 y').2.2 ≤ Nat.log 2 n + 1
    rw [hc₂_eq]
    simpa [hsz₁] using UnionFind.ValidRank.findSteps_le_log_add_one hvr₁ y'
  have hf_eq := UnionFind.compressWithSteps_eq sr.state.uf
    ⟨u.1, Nat.lt_of_lt_of_eq u.2 sr.state.size_eq.symm⟩
  have hf_steps : f.2.2 ≤ Nat.log 2 n + 1 := by
    rw [hf, hf_eq]
    simpa [sr.state.size_eq] using UnionFind.ValidRank.findSteps_le_log_add_one hvr_sr _
  have hsr_trace : sr.trace = c₁.2.2 + c₂.2.2 + 1 := by
    rw [hsr]; rfl
  have hsteps : st.steps + sr.trace + f.2.2 ≤ st.steps + 3 * Nat.log 2 n + 4 := by
    rw [hsr_trace]
    omega
  obtain ⟨r₀, hr₀, hlink_root⟩ := Batteries.UnionFind.root_link hrxroot hryroot
  have hf_root : ∀ i, f.1.rootD i = sr.state.uf.rootD i := fun i ↦ by
    rw [hf]
    exact UnionFind.rootD_compressWithSteps sr.state.uf _ i
  have hrep_val : f.2.1.1 = r₀.1 := by
    rw [hf, hf_eq]
    dsimp only
    rw [hsr_uf, hlink_root, hc₂_rootD u.1, hrx_val]
    simp
  have heq_u_or_c : ∀ i,
      (sr.state.uf.rootD i = r₀.1) ↔
        (st.uf.uf.rootD i = st.uf.uf.rootD u.1 ∨ st.uf.uf.rootD i = st.uf.uf.rootD c.1) := by
    intro i
    rw [hsr_uf, hlink_root, hc₂_rootD, hrx_val, hry_val]
    split_ifs with h
    · simp [h]
    · exact iff_of_false (fun hi_eq ↦ by
        rcases hr₀ with rfl | rfl
        · exact h (Or.inl (hi_eq.trans hrx_val))
        · exact h (Or.inr (hi_eq.trans hry_val))) h
  refine ⟨hvr_f, hsteps, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · intro i
    change f.1.rootD i.1 = f.1.rootD u.1 ↔
      st.uf.uf.rootD i.1 = st.uf.uf.rootD u.1 ∨ st.uf.uf.rootD i.1 = st.uf.uf.rootD c.1
    rw [hf_root i.1, hf_root u.1]
    have hu_r : sr.state.uf.rootD u.1 = r₀.1 := by
      rw [hsr_uf, hlink_root, hc₂_rootD u.1, hrx_val]
      simp
    rw [hu_r]
    exact heq_u_or_c i.1
  · intro i hiu hic
    rw [hf_root i, hsr_uf, hlink_root, hc₂_rootD, hrx_val, hry_val]
    have hnot : ¬ (st.uf.uf.rootD i = st.uf.uf.rootD u.1 ∨
        st.uf.uf.rootD i = st.uf.uf.rootD c.1) := by
      rintro (h | h)
      · exact hiu h
      · exact hic h
    simp [hnot]
  · intro x hxu
    have hxr : f.1.rootD x.1 = r₀.1 := by
      rw [hf_root x.1]
      have hx' : st.uf.uf.Equiv x.1 u.1 ∨ st.uf.uf.Equiv x.1 c.1 := by
        have hfx : sr.state.uf.rootD x.1 = sr.state.uf.rootD u.1 :=
          (hf_root x.1).symm.trans (Eq.trans hxu (hf_root u.1))
        have hu_r : sr.state.uf.rootD u.1 = r₀.1 := by
          rw [hsr_uf, hlink_root, hc₂_rootD u.1, hrx_val]
          simp
        exact (heq_u_or_c x.1).mp (hfx.trans hu_r)
      exact (heq_u_or_c x.1).mpr hx'
    exact ite_eq_left (Fin.ext (hxr.trans hrep_val.symm))
  · intro x hxu hxc
    have hx_root : f.1.rootD x.1 = st.uf.uf.rootD x.1 := by
      rw [hf_root x.1, hsr_uf, hlink_root, hc₂_rootD, hrx_val, hry_val]
      have hnot : ¬ (st.uf.uf.rootD x.1 = st.uf.uf.rootD u.1 ∨
          st.uf.uf.rootD x.1 = st.uf.uf.rootD c.1) := by
        rintro (h | h)
        · exact hxu h
        · exact hxc h
      simp [hnot]
    have hx_ne : st.uf.uf.rootD x.1 ≠ r₀.1 := by
      intro heq
      have hnot : ¬ (st.uf.uf.rootD x.1 = st.uf.uf.rootD u.1 ∨
          st.uf.uf.rootD x.1 = st.uf.uf.rootD c.1) := by
        rintro (h | h)
        · exact hxu h
        · exact hxc h
      rcases hr₀ with rfl | rfl
      · exact hnot (Or.inl (heq.trans hrx_val))
      · exact hnot (Or.inr (heq.trans hry_val))
    refine ite_eq_right_of_ne ?_ (congrArg st.ancestor (Fin.ext hx_root))
    intro heq
    have h1 : f.1.rootD x.1 = f.2.1.1 := congrArg Fin.val heq
    exact hx_ne (hx_root.symm.trans (h1.trans hrep_val))

theorem tarjanUnionAndSetAncestor_aux {n : ℕ} (st : TarjanState n) (u c : Fin n)
    (hvr : UnionFind.ValidRank st.uf.uf) :
    let res := tarjanUnionAndSetAncestor st u c
    UnionFind.ValidRank res.uf.uf ∧
    res.steps ≤ st.steps + 3 * Nat.log 2 n + 4 ∧
    (∀ i : Fin n, res.uf.uf.Equiv i.1 u.1 ↔
      st.uf.uf.Equiv i.1 u.1 ∨ st.uf.uf.Equiv i.1 c.1) ∧
    (∀ i : ℕ, ¬ st.uf.uf.Equiv i u.1 → ¬ st.uf.uf.Equiv i c.1 →
      res.uf.uf.rootD i = st.uf.uf.rootD i) ∧
    (∀ x : Fin n, res.uf.uf.Equiv x.1 u.1 →
      res.ancestor ⟨res.uf.uf.rootD x.1,
        Nat.lt_of_lt_of_eq (Batteries.UnionFind.rootD_lt.mpr
          (Nat.lt_of_lt_of_eq x.2 res.uf.size_eq.symm)) res.uf.size_eq⟩ = u) ∧
    (∀ x : Fin n, ¬ st.uf.uf.Equiv x.1 u.1 → ¬ st.uf.uf.Equiv x.1 c.1 →
      res.ancestor ⟨res.uf.uf.rootD x.1,
        Nat.lt_of_lt_of_eq (Batteries.UnionFind.rootD_lt.mpr
          (Nat.lt_of_lt_of_eq x.2 res.uf.size_eq.symm)) res.uf.size_eq⟩ =
      st.ancestor ⟨st.uf.uf.rootD x.1,
        Nat.lt_of_lt_of_eq (Batteries.UnionFind.rootD_lt.mpr
          (Nat.lt_of_lt_of_eq x.2 st.uf.size_eq.symm)) st.uf.size_eq⟩) ∧
    res.color = st.color ∧
    res.ans = st.ans := by
  dsimp only
  rw [tarjanUnionAndSetAncestor_eq_mk st u c]
  exact tarjanUnionAndSetAncestor_core st u c hvr _ rfl _ rfl

/-- `inSubtree hT r w x` holds when vertex `w` lies on the unique `r`-to-`x` path in `T`. -/
@[expose] def inSubtree {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r w x : V) : Prop :=
  w ∈ (treePath hT r x).support

theorem inSubtree_self {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r w : V) :
    inSubtree hT r w w :=
  SimpleGraph.Walk.end_mem_support _

theorem inSubtree_trans {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {r a b c : V}
    (hab : inSubtree hT r a b) (hbc : inSubtree hT r b c) : inSubtree hT r a c := by
  unfold inSubtree at *
  rw [treePath_split_of_mem_support hT hbc, SimpleGraph.Walk.support_append]
  exact List.mem_append_left _ hab

theorem inSubtree_depth_le {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {r a b : V}
    (hab : inSubtree hT r a b) : treeDepth hT r a ≤ treeDepth hT r b := by
  have := treeDepth_eq_add_of_mem_support hT hab
  omega

theorem inSubtree_eq_of_depth_eq {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r a b : V} (hab : inSubtree hT r a b) (heq : treeDepth hT r a = treeDepth hT r b) :
    a = b := by
  have hadd := treeDepth_eq_add_of_mem_support hT hab
  have hlen0 : (treePath hT a b).length = 0 := by omega
  exact (SimpleGraph.Walk.length_eq_zero_iff.mp hlen0).eq

private theorem treePath_concat_of_adj' {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) {v u : V} (hvu : T.Adj v u) (hnot : u ∉ (treePath hT r v).support) :
    treePath hT r u = (treePath hT r v).concat hvu := by
  have hp : ((treePath hT r v).concat hvu).IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_concat]
    exact List.nodup_append.mpr ⟨(treePath_isPath hT r v).support_nodup, List.nodup_singleton u,
      fun a ha b hb hab ↦ by
        simp only [List.mem_singleton] at hb
        subst hb hab
        exact hnot ha⟩
  exact (eq_treePath_of_isPath hT hp).symm

theorem inSubtree_of_child {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {r u c : V}
    (huc : T.Adj u c) (hdep : treeDepth hT r u + 1 = treeDepth hT r c) :
    inSubtree hT r u c ∧ treePath hT r c = (treePath hT r u).concat huc := by
  have hnot : c ∉ (treePath hT r u).support := by
    intro hmem
    have := inSubtree_depth_le hT hmem
    omega
  have hp := treePath_concat_of_adj' hT r huc hnot
  refine ⟨?_, hp⟩
  unfold inSubtree
  rw [hp, SimpleGraph.Walk.support_concat]
  exact List.mem_append_left _ (SimpleGraph.Walk.end_mem_support _)

theorem inSubtree_child_disjoint_root {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r u c x : V} (huc : T.Adj u c) (hdep : treeDepth hT r u + 1 = treeDepth hT r c)
    (hcx : inSubtree hT r c x) : inSubtree hT r u x ∧ x ≠ u := by
  have huc_sub := (inSubtree_of_child hT huc hdep).1
  refine ⟨inSubtree_trans hT huc_sub hcx, ?_⟩
  rintro rfl
  have := inSubtree_depth_le hT hcx
  omega

private theorem mem_takeUntil_or_symm {V : Type*} [DecidableEq V] {G : SimpleGraph V} :
    ∀ {a b : V} (p : G.Walk a b) {x y : V} (hx : x ∈ p.support) (hy : y ∈ p.support),
      x ∈ (p.takeUntil y hy).support ∨ y ∈ (p.takeUntil x hx).support
  | _, _, .nil, x, y, hx, hy => by
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx hy
    subst hx hy
    exact Or.inl (SimpleGraph.Walk.start_mem_support _)
  | u, _, .cons h q, x, y, hx, hy => by
    by_cases huy : u = y
    · subst huy
      exact Or.inr (SimpleGraph.Walk.start_mem_support _)
    · by_cases hux : u = x
      · subst hux
        exact Or.inl (SimpleGraph.Walk.start_mem_support _)
      · have hx' : x ∈ q.support := by
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
          exact hx.resolve_left (Ne.symm hux)
        have hy' : y ∈ q.support := by
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hy
          exact hy.resolve_left (Ne.symm huy)
        rcases mem_takeUntil_or_symm q hx' hy' with h1 | h2
        · left
          rw [SimpleGraph.Walk.takeUntil.eq_def]
          simp only [huy, ↓reduceDIte, SimpleGraph.Walk.support_cons, List.mem_cons]
          exact Or.inr h1
        · right
          rw [SimpleGraph.Walk.takeUntil.eq_def]
          simp only [hux, ↓reduceDIte, SimpleGraph.Walk.support_cons, List.mem_cons]
          exact Or.inr h2

theorem inSubtree_disjoint_of_ne_children {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {r u c₁ c₂ x : V} (hne : c₁ ≠ c₂)
    (h1 : T.Adj u c₁ ∧ treeDepth hT r u + 1 = treeDepth hT r c₁)
    (h2 : T.Adj u c₂ ∧ treeDepth hT r u + 1 = treeDepth hT r c₂)
    (hx1 : inSubtree hT r c₁ x) (hx2 : inSubtree hT r c₂ x) : False := by
  classical
  rcases mem_takeUntil_or_symm (treePath hT r x) hx1 hx2 with h12 | h21
  · have hpath : ((treePath hT r x).takeUntil c₂ hx2).IsPath :=
      (treePath_isPath hT r x).takeUntil _
    rw [eq_treePath_of_isPath hT hpath] at h12
    exact hne (inSubtree_eq_of_depth_eq hT h12 (by omega))
  · have hpath : ((treePath hT r x).takeUntil c₁ hx1).IsPath :=
      (treePath_isPath hT r x).takeUntil _
    rw [eq_treePath_of_isPath hT hpath] at h21
    exact hne (inSubtree_eq_of_depth_eq hT h21 (by omega)).symm

theorem inSubtree_iff_eq_or_exists_child {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r u x : V} :
    inSubtree hT r u x ↔
      x = u ∨ ∃ c, (T.Adj u c ∧ treeDepth hT r u + 1 = treeDepth hT r c) ∧ inSubtree hT r c x := by
  constructor
  · intro hux
    by_cases hxu : x = u
    · exact Or.inl hxu
    · right
      have hsplit := treePath_split_of_mem_support hT hux
      cases hq : treePath hT u x with
      | nil => exact absurd rfl hxu
      | cons huc q =>
        rename_i c
        have hnd : (treePath hT r x).support.Nodup := (treePath_isPath hT r x).support_nodup
        rw [hsplit, hq, SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons,
          List.tail_cons, List.nodup_append] at hnd
        have hc_not : c ∉ (treePath hT r u).support := fun hmem ↦
          hnd.2.2 c hmem c (SimpleGraph.Walk.start_mem_support q) rfl
        have hpc : treePath hT r c = (treePath hT r u).concat huc :=
          treePath_concat_of_adj' hT r huc hc_not
        have hdep : treeDepth hT r u + 1 = treeDepth hT r c := by
          rw [treeDepth_def, treeDepth_def, hpc, SimpleGraph.Walk.length_concat]
        have hcx : inSubtree hT r c x := by
          unfold inSubtree
          rw [hsplit, hq, SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons,
            List.tail_cons]
          exact List.mem_append_right _ (SimpleGraph.Walk.start_mem_support q)
        exact ⟨c, ⟨huc, hdep⟩, hcx⟩
  · rintro (rfl | ⟨c, ⟨huc, hdep⟩, hcx⟩)
    · exact inSubtree_self hT r x
    · exact (inSubtree_child_disjoint_root hT huc hdep hcx).1

theorem treeLCA_eq_of_inSubtree {V : Type*} {T : SimpleGraph V} [DecidableEq V]
    (hT : T.IsTree) {r u x : V} (hux : inSubtree hT r u x) :
    treeLCA hT r u x = u := by
  have hu_ca : u ∈ commonAncestors hT r u x := by
    rw [commonAncestors_def, Finset.mem_inter, List.mem_toFinset, List.mem_toFinset]
    exact ⟨inSubtree_self hT r u, hux⟩
  have hl_ca := treeLCA_mem_commonAncestors hT r u x
  have hl_u : inSubtree hT r (treeLCA hT r u x) u := by
    rw [commonAncestors_def, Finset.mem_inter, List.mem_toFinset, List.mem_toFinset] at hl_ca
    exact hl_ca.1
  have hle : treeDepth hT r u ≤ treeDepth hT r (treeLCA hT r u x) :=
    treeDepth_le_treeDepth_lca hT r u x hu_ca
  have hle2 : treeDepth hT r (treeLCA hT r u x) ≤ treeDepth hT r u :=
    inSubtree_depth_le hT hl_u
  exact inSubtree_eq_of_depth_eq hT hl_u (le_antisymm hle2 hle)

theorem treeLCA_symm {V : Type*} {T : SimpleGraph V} [DecidableEq V]
    (hT : T.IsTree) (r u v : V) :
    treeLCA hT r u v = treeLCA hT r v u := by
  have hca : commonAncestors hT r u v = commonAncestors hT r v u := by
    rw [commonAncestors_def, commonAncestors_def, Finset.inter_comm]
  have h1 := treeLCA_mem_commonAncestors hT r u v
  have h2 := treeLCA_mem_commonAncestors hT r v u
  have h1' : treeLCA hT r u v ∈ commonAncestors hT r v u := hca ▸ h1
  have h2' : treeLCA hT r v u ∈ commonAncestors hT r u v := hca.symm ▸ h2
  have hd1 : treeDepth hT r (treeLCA hT r u v) = treeDepth hT r (treeLCA hT r v u) :=
    le_antisymm (treeDepth_le_treeDepth_lca hT r v u h1')
      (treeDepth_le_treeDepth_lca hT r u v h2')
  have hsub1 : inSubtree hT r (treeLCA hT r u v) u := by
    rw [commonAncestors_def, Finset.mem_inter, List.mem_toFinset, List.mem_toFinset] at h1
    exact h1.1
  have hsub2 : inSubtree hT r (treeLCA hT r v u) u := by
    rw [commonAncestors_def, Finset.mem_inter, List.mem_toFinset, List.mem_toFinset] at h2
    exact h2.2
  rcases mem_takeUntil_or_symm (treePath hT r u) hsub1 hsub2 with hA | hB
  · have hp : ((treePath hT r u).takeUntil (treeLCA hT r v u) hsub2).IsPath :=
      (treePath_isPath hT r u).takeUntil _
    rw [eq_treePath_of_isPath hT hp] at hA
    exact inSubtree_eq_of_depth_eq hT hA hd1
  · have hp : ((treePath hT r u).takeUntil (treeLCA hT r u v) hsub1).IsPath :=
      (treePath_isPath hT r u).takeUntil _
    rw [eq_treePath_of_isPath hT hp] at hB
    exact (inSubtree_eq_of_depth_eq hT hB hd1.symm).symm

theorem treeLCA_child_eq_parent {V : Type*} {T : SimpleGraph V} [DecidableEq V]
    (hT : T.IsTree) {r u c x : V}
    (huc : T.Adj u c) (hdep : treeDepth hT r u + 1 = treeDepth hT r c)
    (hnot : ¬ inSubtree hT r c x) :
    treeLCA hT r c x = treeLCA hT r u x := by
  have hpc := (inSubtree_of_child hT huc hdep).2
  have hca : commonAncestors hT r c x = commonAncestors hT r u x := by
    rw [commonAncestors_def, commonAncestors_def]
    ext w
    simp only [Finset.mem_inter, List.mem_toFinset, hpc,
      SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton]
    constructor
    · rintro ⟨hw | rfl, hwx⟩
      · exact ⟨hw, hwx⟩
      · exact absurd hwx hnot
    · rintro ⟨hw, hwx⟩
      exact ⟨Or.inl hw, hwx⟩
  have h1 : treeLCA hT r c x ∈ commonAncestors hT r u x :=
    hca ▸ treeLCA_mem_commonAncestors hT r c x
  have h2 : treeLCA hT r u x ∈ commonAncestors hT r c x :=
    hca.symm ▸ treeLCA_mem_commonAncestors hT r u x
  have hd : treeDepth hT r (treeLCA hT r c x) = treeDepth hT r (treeLCA hT r u x) :=
    le_antisymm (treeDepth_le_treeDepth_lca hT r u x h1)
      (treeDepth_le_treeDepth_lca hT r c x h2)
  have hsub1 : inSubtree hT r (treeLCA hT r c x) x := by
    rw [commonAncestors_def, Finset.mem_inter, List.mem_toFinset, List.mem_toFinset] at h1
    exact h1.2
  have hsub2 : inSubtree hT r (treeLCA hT r u x) x := by
    rw [commonAncestors_def, Finset.mem_inter, List.mem_toFinset, List.mem_toFinset] at h2
    exact h2.2
  rcases mem_takeUntil_or_symm (treePath hT r x) hsub1 hsub2 with hA | hB
  · have hp : ((treePath hT r x).takeUntil (treeLCA hT r u x) hsub2).IsPath :=
      (treePath_isPath hT r x).takeUntil _
    rw [eq_treePath_of_isPath hT hp] at hA
    exact inSubtree_eq_of_depth_eq hT hA hd
  · have hp : ((treePath hT r x).takeUntil (treeLCA hT r c x) hsub1).IsPath :=
      (treePath_isPath hT r x).takeUntil _
    rw [eq_treePath_of_isPath hT hp] at hB
    exact (inSubtree_eq_of_depth_eq hT hB hd.symm).symm

private noncomputable def subtreeFinset {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    (r u : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun x ↦ inSubtree hT r u x

private theorem subtreeFinset_card_eq {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    (r u : Fin n) (children : Fin n → List (Fin n)) (hch_nd : (children u).Nodup)
    (hch : ∀ v, v ∈ children u ↔ T.Adj u v ∧ treeDepth hT r u + 1 = treeDepth hT r v) :
    (subtreeFinset hT r u).card =
      1 + ((children u).map fun c ↦ (subtreeFinset hT r c).card).sum := by
  classical
  have hpart : subtreeFinset hT r u =
      insert u ((children u).toFinset.biUnion fun c ↦ subtreeFinset hT r c) := by
    ext x
    simp only [subtreeFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_biUnion, List.mem_toFinset]
    rw [inSubtree_iff_eq_or_exists_child hT]
    constructor
    · rintro (rfl | ⟨c, hc, hcx⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨c, (hch c).mpr hc, hcx⟩
    · rintro (rfl | ⟨c, hc, hcx⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨c, (hch c).mp hc, hcx⟩
  have hu_not : u ∉ (children u).toFinset.biUnion fun c ↦ subtreeFinset hT r c := by
    simp only [Finset.mem_biUnion, List.mem_toFinset, subtreeFinset, Finset.mem_filter,
      Finset.mem_univ, true_and, not_exists, not_and]
    intro c hc hcu
    obtain ⟨huc, hdep⟩ := (hch c).mp hc
    exact (inSubtree_child_disjoint_root hT huc hdep hcu).2 rfl
  have hdisj : Set.PairwiseDisjoint ((children u).toFinset : Set (Fin n))
      (fun c ↦ subtreeFinset hT r c) := by
    intro c₁ hc₁ c₂ hc₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [subtreeFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    simp only [Finset.mem_coe, List.mem_toFinset] at hc₁ hc₂
    exact inSubtree_disjoint_of_ne_children hT hne ((hch c₁).mp hc₁) ((hch c₂).mp hc₂) hx1 hx2
  rw [hpart, Finset.card_insert_of_notMem hu_not, Finset.card_biUnion hdisj]
  have hsum : (∑ c ∈ (children u).toFinset, (subtreeFinset hT r c).card) =
      ((children u).map fun c ↦ (subtreeFinset hT r c).card).sum := by
    rw [← List.sum_toFinset _ hch_nd]
  omega

private theorem subtreeFinset_sum_eq {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    (r u : Fin n) (children : Fin n → List (Fin n)) (hch_nd : (children u).Nodup)
    (hch : ∀ v, v ∈ children u ↔ T.Adj u v ∧ treeDepth hT r u + 1 = treeDepth hT r v)
    (f : Fin n → ℕ) :
    (∑ v ∈ subtreeFinset hT r u, f v) =
      f u + ((children u).map fun c ↦ ∑ v ∈ subtreeFinset hT r c, f v).sum := by
  classical
  have hpart : subtreeFinset hT r u =
      insert u ((children u).toFinset.biUnion fun c ↦ subtreeFinset hT r c) := by
    ext x
    simp only [subtreeFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_biUnion, List.mem_toFinset]
    rw [inSubtree_iff_eq_or_exists_child hT]
    constructor
    · rintro (rfl | ⟨c, hc, hcx⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨c, (hch c).mpr hc, hcx⟩
    · rintro (rfl | ⟨c, hc, hcx⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨c, (hch c).mp hc, hcx⟩
  have hu_not : u ∉ (children u).toFinset.biUnion fun c ↦ subtreeFinset hT r c := by
    simp only [Finset.mem_biUnion, List.mem_toFinset, subtreeFinset, Finset.mem_filter,
      Finset.mem_univ, true_and, not_exists, not_and]
    intro c hc hcu
    obtain ⟨huc, hdep⟩ := (hch c).mp hc
    exact (inSubtree_child_disjoint_root hT huc hdep hcu).2 rfl
  have hdisj : Set.PairwiseDisjoint ((children u).toFinset : Set (Fin n))
      (fun c ↦ subtreeFinset hT r c) := by
    intro c₁ hc₁ c₂ hc₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [subtreeFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    simp only [Finset.mem_coe, List.mem_toFinset] at hc₁ hc₂
    exact inSubtree_disjoint_of_ne_children hT hne ((hch c₁).mp hc₁) ((hch c₂).mp hc₂) hx1 hx2
  rw [hpart, Finset.sum_insert hu_not, Finset.sum_biUnion hdisj]
  have hsum : (∑ c ∈ (children u).toFinset, ∑ v ∈ subtreeFinset hT r c, f v) =
      ((children u).map fun c ↦ ∑ v ∈ subtreeFinset hT r c, f v).sum := by
    rw [← List.sum_toFinset _ hch_nd]
  omega

private theorem tarjanDFS_steps_le {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r : Fin n)
    (children : Fin n → List (Fin n)) (queries : Fin n → List (ℕ × Fin n))
    (hch_nd : ∀ u, (children u).Nodup)
    (hch : ∀ u v, v ∈ children u ↔ T.Adj u v ∧ treeDepth hT r u + 1 = treeDepth hT r v) :
    ∀ (fuel : ℕ) (u : Fin n) (st : TarjanState n),
      n - treeDepth hT r u ≤ fuel →
      UnionFind.ValidRank st.uf.uf →
      let res := tarjanDFS children queries fuel u st
      UnionFind.ValidRank res.uf.uf ∧
      res.steps ≤ st.steps +
        (subtreeFinset hT r u).card +
        (∑ v ∈ subtreeFinset hT r u, (children v).length) * (3 * Nat.log 2 n + 4) +
        (∑ v ∈ subtreeFinset hT r u, (queries v).length) * (Nat.log 2 n + 2)
  | 0, u, st, hfuel, _ => by
    have hlt := treeDepth_lt_card hT r u
    omega
  | fuel + 1, u, st, hfuel, hvr => by
    simp only [tarjanDFS]
    let st0 : TarjanState n := { st with ancestor := fun x ↦ if x = u then u else st.ancestor x }
    have hfold_ch : ∀ (cs : List (Fin n)) (acc : TarjanState n),
        (∀ c ∈ cs, c ∈ children u) →
        UnionFind.ValidRank acc.uf.uf →
        let res := cs.foldl (fun acc c ↦
          let acc' := tarjanDFS children queries fuel c acc
          tarjanUnionAndSetAncestor acc' u c) acc
        UnionFind.ValidRank res.uf.uf ∧
        res.steps ≤ acc.steps +
          (cs.map fun c ↦ (subtreeFinset hT r c).card).sum +
          (cs.map fun c ↦ (∑ v ∈ subtreeFinset hT r c, (children v).length)).sum *
            (3 * Nat.log 2 n + 4) +
          cs.length * (3 * Nat.log 2 n + 4) +
          (cs.map fun c ↦ (∑ v ∈ subtreeFinset hT r c, (queries v).length)).sum *
            (Nat.log 2 n + 2) := by
      intro cs
      induction cs with
      | nil =>
        intro acc _ hvr_a
        exact ⟨hvr_a, by simp⟩
      | cons c cs ih =>
        intro acc hcs hvr_a
        simp only [List.foldl_cons, List.map_cons, List.sum_cons, List.length_cons]
        have hc_ch := hcs c (List.mem_cons_self)
        obtain ⟨_, hdep_c⟩ := (hch u c).mp hc_ch
        have hlt_c := treeDepth_lt_card hT r c
        have hc_fuel : n - treeDepth hT r c ≤ fuel := by omega
        have hrec := tarjanDFS_steps_le hT r children queries hch_nd hch fuel c acc hc_fuel hvr_a
        have hu_aux := tarjanUnionAndSetAncestor_aux (tarjanDFS children queries fuel c acc)
          u c hrec.1
        have hih := ih (tarjanUnionAndSetAncestor (tarjanDFS children queries fuel c acc) u c)
          (fun w hw ↦ hcs w (List.mem_cons_of_mem c hw)) hu_aux.1
        refine ⟨hih.1, ?_⟩
        have hs1 := hrec.2
        have hs2 := hu_aux.2.1
        have hs3 := hih.2
        dsimp only at hs1 hs2 hs3 ⊢
        have hmul1 :
            ((∑ v ∈ subtreeFinset hT r c, (children v).length) +
              (cs.map fun c ↦ ∑ v ∈ subtreeFinset hT r c, (children v).length).sum) *
              (3 * Nat.log 2 n + 4) =
            (∑ v ∈ subtreeFinset hT r c, (children v).length) * (3 * Nat.log 2 n + 4) +
            (cs.map fun c ↦ ∑ v ∈ subtreeFinset hT r c, (children v).length).sum *
              (3 * Nat.log 2 n + 4) := by ring
        have hmul2 :
            (cs.length + 1) * (3 * Nat.log 2 n + 4) =
            cs.length * (3 * Nat.log 2 n + 4) + (3 * Nat.log 2 n + 4) := by ring
        have hmul3 :
            ((∑ v ∈ subtreeFinset hT r c, (queries v).length) +
              (cs.map fun c ↦ ∑ v ∈ subtreeFinset hT r c, (queries v).length).sum) *
              (Nat.log 2 n + 2) =
            (∑ v ∈ subtreeFinset hT r c, (queries v).length) * (Nat.log 2 n + 2) +
            (cs.map fun c ↦ ∑ v ∈ subtreeFinset hT r c, (queries v).length).sum *
              (Nat.log 2 n + 2) := by ring
        omega
    have hch_res := hfold_ch (children u) st0 (fun _ h ↦ h) hvr
    let st1 := (children u).foldl (fun acc c ↦
      let acc' := tarjanDFS children queries fuel c acc
      tarjanUnionAndSetAncestor acc' u c) st0
    let st2 : TarjanState n :=
      { st1 with
        color := fun x ↦ if x = u then true else st1.color x
        steps := st1.steps + 1 }
    have hfold_q : ∀ (qs_u : List (ℕ × Fin n)) (acc : TarjanState n),
        UnionFind.ValidRank acc.uf.uf →
        let res := qs_u.foldl (fun acc q ↦
          if acc.color q.2 then
            let res := tarjanFind acc q.2
            { res.1 with
              ans := fun idx ↦ if idx = q.1 then res.1.ancestor res.2 else res.1.ans idx
              steps := res.1.steps + 1 }
          else
            { acc with steps := acc.steps + 1 }) acc
        UnionFind.ValidRank res.uf.uf ∧
        res.steps ≤ acc.steps + qs_u.length * (Nat.log 2 n + 2) := by
      intro qs_u
      induction qs_u with
      | nil =>
        intro acc hvr_a
        exact ⟨hvr_a, by simp⟩
      | cons q qs_u ih =>
        intro acc hvr_a
        simp only [List.foldl_cons, List.length_cons]
        by_cases hcol : acc.color q.2 = true
        · simp only [hcol, ↓reduceIte]
          have hvr_f := tarjanFind_validRank acc q.2 hvr_a
          have hfs := tarjanFind_steps_le acc q.2 hvr_a
          have hih := ih ({ (tarjanFind acc q.2).1 with
              ans := fun idx ↦
                if idx = q.1 then (tarjanFind acc q.2).1.ancestor (tarjanFind acc q.2).2
                else (tarjanFind acc q.2).1.ans idx
              steps := (tarjanFind acc q.2).1.steps + 1 }) hvr_f
          refine ⟨hih.1, ?_⟩
          have hstep_q := hih.2
          have hmul : (qs_u.length + 1) * (Nat.log 2 n + 2) =
              qs_u.length * (Nat.log 2 n + 2) + (Nat.log 2 n + 2) := by ring
          dsimp only at hstep_q ⊢
          omega
        · have hcolF : acc.color q.2 = false := Bool.eq_false_iff.mpr hcol
          simp only [hcolF, Bool.false_eq_true, ↓reduceIte]
          have hih := ih { acc with steps := acc.steps + 1 } hvr_a
          refine ⟨hih.1, ?_⟩
          have hstep_q := hih.2
          have hmul : (qs_u.length + 1) * (Nat.log 2 n + 2) =
              qs_u.length * (Nat.log 2 n + 2) + (Nat.log 2 n + 2) := by ring
          dsimp only at hstep_q ⊢
          omega
    have hq_res := hfold_q (queries u) st2 hch_res.1
    refine ⟨hq_res.1, ?_⟩
    have hcard := subtreeFinset_card_eq hT r u children (hch_nd u) (hch u)
    have hsum_ch := subtreeFinset_sum_eq hT r u children (hch_nd u) (hch u)
      (fun v ↦ (children v).length)
    have hsum_q := subtreeFinset_sum_eq hT r u children (hch_nd u) (hch u)
      (fun v ↦ (queries v).length)
    have hmul_ch :
        (∑ v ∈ subtreeFinset hT r u, (children v).length) * (3 * Nat.log 2 n + 4) =
        ((children u).map fun c ↦ ∑ v ∈ subtreeFinset hT r c, (children v).length).sum *
          (3 * Nat.log 2 n + 4) +
        (children u).length * (3 * Nat.log 2 n + 4) := by
      rw [hsum_ch]
      ring
    have hmul_q :
        (∑ v ∈ subtreeFinset hT r u, (queries v).length) * (Nat.log 2 n + 2) =
        ((children u).map fun c ↦ ∑ v ∈ subtreeFinset hT r c, (queries v).length).sum *
          (Nat.log 2 n + 2) +
        (queries u).length * (Nat.log 2 n + 2) := by
      rw [hsum_q]
      ring
    have h1 := hch_res.2
    have h2 := hq_res.2
    dsimp only [st2, st1, st0] at h1 h2 ⊢
    omega

/-- Worst-case `O((n + m) log n)` step bound for `tarjanOfflineLCAAlg`. -/
theorem tarjanOfflineLCAAlg_steps_le {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    (parent : Fin n → Fin n) (r : Fin n)
    (hparent : ∀ v ≠ r, T.Adj (parent v) v ∧ treeDepth hT r (parent v) + 1 = treeDepth hT r v)
    (qs : List (Fin n × Fin n)) :
    (tarjanOfflineLCAAlg n parent r qs).steps ≤
      n + qs.length + n * (3 * Nat.log 2 n + 5) + 2 * qs.length * (Nat.log 2 n + 2) := by
  unfold tarjanOfflineLCAAlg
  dsimp only
  let chRes := buildChildren n parent r
  let qRes := buildQueryAdj qs
  let initSt : TarjanState n :=
    { uf := UnionFind.init n
      ancestor := id
      color := fun _ ↦ false
      ans := fun _ ↦ r
      steps := chRes.steps + qRes.steps }
  have hvr0 : UnionFind.ValidRank initSt.uf.uf := UnionFind.ValidRank.ofSize n
  have hch_nd : ∀ u, (chRes.val u).Nodup := fun u ↦ buildChildren_nodup n parent r u
  have hch : ∀ u v, v ∈ chRes.val u ↔ T.Adj u v ∧ treeDepth hT r u + 1 = treeDepth hT r v :=
    fun u v ↦ mem_buildChildren_iff_adj hT parent r hparent u v
  have hdfs := tarjanDFS_steps_le hT r chRes.val qRes.val hch_nd hch n r initSt
    (by simp [treeDepth_self]) hvr0
  have hcard : (subtreeFinset hT r r).card ≤ n := by
    classical
    exact (Finset.card_le_univ _).trans (by simp)
  have hsum_ch : (∑ v ∈ subtreeFinset hT r r, (chRes.val v).length) ≤ n := by
    refine (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans ?_
    have hdisj : ∀ v : Fin n,
        (chRes.val v).length = ((Finset.univ : Finset (Fin n)).filter fun x ↦
          x ≠ r ∧ parent x = v).card := by
      intro v
      rw [← List.toFinset_card_of_nodup (buildChildren_nodup n parent r v)]
      congr 1
      ext x
      simp [mem_buildChildren_iff]
    simp_rw [hdisj]
    have hsum_card : (∑ v : Fin n,
        ((Finset.univ : Finset (Fin n)).filter fun x ↦ x ≠ r ∧ parent x = v).card) =
        ((Finset.univ : Finset (Fin n)).biUnion fun v ↦
          (Finset.univ : Finset (Fin n)).filter fun x ↦ x ≠ r ∧ parent x = v).card := by
      rw [Finset.card_biUnion]
      intro v₁ _ v₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      exact hne (hx1.2.symm.trans hx2.2)
    rw [hsum_card]
    exact (Finset.card_le_univ _).trans (by simp)
  have hsum_q : (∑ v ∈ subtreeFinset hT r r, (qRes.val v).length) ≤ 2 * qs.length := by
    refine (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans ?_
    exact buildQueryAdj_sum_length_le qs
  have hch_s : chRes.steps = n := buildChildren_steps n parent r
  have hq_s : qRes.steps = qs.length := buildQueryAdj_steps qs
  have hmul1 : (∑ v ∈ subtreeFinset hT r r, (chRes.val v).length) * (3 * Nat.log 2 n + 4) ≤
      n * (3 * Nat.log 2 n + 4) := Nat.mul_le_mul_right _ hsum_ch
  have hmul2 : (∑ v ∈ subtreeFinset hT r r, (qRes.val v).length) * (Nat.log 2 n + 2) ≤
      2 * qs.length * (Nat.log 2 n + 2) := Nat.mul_le_mul_right _ hsum_q
  have hmul3 : n + n * (3 * Nat.log 2 n + 4) = n * (3 * Nat.log 2 n + 5) := by ring
  have hsteps := hdfs.2
  dsimp only [initSt, chRes, qRes] at hsteps hmul1 hmul2 hch_s hq_s ⊢
  omega

end TarjanOfflineLCA

end Papers.arxiv_2309_01632
