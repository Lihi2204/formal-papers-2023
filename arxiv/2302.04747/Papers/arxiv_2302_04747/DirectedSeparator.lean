module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Friggstad, Ramin Mousavi, "An
   $O(\log k)$-Approximation for Directed Steiner Tree in Planar Graphs", arXiv:2302.04747,
   https://arxiv.org/abs/2302.04747. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04747.PlanarSeparator

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Directed Separators and Multi-Rooted Partial Arborescences

This module formalizes shortest-path arborescences, Corollary 4, and
Definition 9 of Friggstad and Mousavi
(`arXiv:2302.04747`):

* Existence of lexicographic `(cost, hops)` shortest-path (BFS) arborescences for both single-root
  and multi-root instances (handling zero-cost edges and parallel directed edges).
* Sub-arborescences spanned by marked vertices (`PartialArborescence.subArborescence`).
* **Corollary 4**: directed three-path planar separator.
* **Definition 9**: multi-rooted partial arborescence.

## Main definitions

* `Papers.arxiv_2302_04747.diwalkToUWalk`: embedding of directed walks as undirected dart walks.
* `Papers.arxiv_2302_04747.PartialArborescence.subArborescence`: sub-arborescence spanned by a
  finite set of marked vertices.
* `Papers.arxiv_2302_04747.MultiRootedPartialArborescence`: Definition 9.

## Main results

* `Papers.arxiv_2302_04747.exists_list_filter_equiv`: index bijection for `List.filter`.
* `Papers.arxiv_2302_04747.exists_multiSource_bfs_arborescences`: pairwise vertex-disjoint
  shortest-path arborescences covering all vertices reachable from `roots`.
* `Papers.arxiv_2302_04747.exists_isBFSArborescence`: single-root BFS arborescence existence.
* `Papers.arxiv_2302_04747.directed_separator`: Corollary 4.
-/

public section

namespace Papers.arxiv_2302_04747

open Cslib.Complexity Cslib.Complexity.Graph
open scoped List

/-! ### List Filter Index Equivalence -/

/-- Canonical equivalence between indices of `l.filter p` and indices of `l` satisfying `p`. -/
theorem exists_list_filter_equiv {α : Type*} (l : List α) (p : α → Bool) :
    ∃ e : Fin (l.filter p).length ≃ {i : Fin l.length // p l[i] = true},
      ∀ j : Fin (l.filter p).length, (l.filter p)[j] = l[(e j).1] := by
  induction l with
  | nil =>
    refine ⟨{
      toFun := fun j => (Nat.not_lt_zero j.val j.isLt).elim
      invFun := fun j => (Nat.not_lt_zero j.1.val j.1.isLt).elim
      left_inv := fun j => (Nat.not_lt_zero j.val j.isLt).elim
      right_inv := fun j => (Nat.not_lt_zero j.1.val j.1.isLt).elim
    }, fun j => (Nat.not_lt_zero j.val j.isLt).elim⟩
  | cons x xs ih =>
    obtain ⟨e, he⟩ := ih
    cases hx : p x
    · have hlen : ((x :: xs).filter p).length = (xs.filter p).length := by simp [hx]
      let lift : {i : Fin xs.length // p xs[i] = true} ≃
          {i : Fin (x :: xs).length // p (x :: xs)[i] = true} :=
        { toFun := fun ⟨i, hi⟩ => ⟨i.succ, hi⟩
          invFun := fun ⟨i, hi⟩ =>
            match i with
            | ⟨0, _⟩ => absurd hi (by simp [hx])
            | ⟨k + 1, hk⟩ => ⟨⟨k, Nat.lt_of_succ_lt_succ hk⟩, hi⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨⟨i, hi⟩, hpi⟩ => by
            cases i with
            | zero => exact absurd hpi (by simp [hx])
            | succ k => rfl }
      refine ⟨(finCongr hlen).trans (e.trans lift), fun j => ?_⟩
      simpa [hx, lift] using he (finCongr hlen j)
    · have hlen : ((x :: xs).filter p).length = (xs.filter p).length + 1 := by simp [hx]
      let split : Option {i : Fin xs.length // p xs[i] = true} ≃
          {i : Fin (x :: xs).length // p (x :: xs)[i] = true} :=
        { toFun := fun o =>
            match o with
            | none => ⟨0, by simpa using hx⟩
            | some ⟨i, hi⟩ => ⟨i.succ, hi⟩
          invFun := fun ⟨i, hi⟩ =>
            match i with
            | ⟨0, _⟩ => none
            | ⟨k + 1, hk⟩ => some ⟨⟨k, Nat.lt_of_succ_lt_succ hk⟩, hi⟩
          left_inv := fun o => by cases o <;> rfl
          right_inv := fun ⟨⟨i, hi⟩, _⟩ => by cases i <;> rfl }
      let e' : Fin ((x :: xs).filter p).length ≃
          {i : Fin (x :: xs).length // p (x :: xs)[i] = true} :=
        (finCongr hlen).trans ((finSuccEquiv (xs.filter p).length).trans
          ((Equiv.optionCongr e).trans split))
      refine ⟨e', fun j => ?_⟩
      rcases j with ⟨j, hj⟩
      cases j with
      | zero => simp [e', hx, split]
      | succ k =>
        have hk : k < (xs.filter p).length := by omega
        have hsucc : finSuccEquiv (xs.filter p).length ⟨k + 1, by omega⟩ = some ⟨k, hk⟩ := rfl
        have hstep : (e' ⟨k + 1, hj⟩).1 = (e ⟨k, hk⟩).1.succ := by
          simp [e', hsucc, split]
        have hval : ((x :: xs).filter p)[k + 1]'hj = (xs.filter p)[k]'hk := by
          simp [hx]
        have hrhs : (x :: xs)[(e' ⟨k + 1, hj⟩).1] = xs[(e ⟨k, hk⟩).1] := by
          simp [hstep]
        rw [Fin.getElem_fin, hval, hrhs]
        exact he ⟨k, hk⟩

/-! ### Helper Lemmas on Directed Walks and Peeling Last Edges -/

/-- Peeling the last edge of a directed walk `a ++ [e]`. -/
theorem isDiwalk_append_singleton {G : Graph} {F : Finset (Fin G.edges.length)}
    {u v : ℕ} {a : List (Fin G.edges.length)} {e : Fin G.edges.length}
    (ha : IsDiwalk G F u v (a ++ [e])) :
    e ∈ F ∧ (G.edges[e]).2 = v ∧ IsDiwalk G F u (G.edges[e]).1 a := by
  induction a generalizing u with
  | nil =>
    rw [List.nil_append, isDiwalk_cons, isDiwalk_nil] at ha
    rw [isDiwalk_nil]
    exact ⟨ha.1, ha.2.2, ha.2.1.symm⟩
  | cons b bs ih =>
    rw [List.cons_append, isDiwalk_cons] at ha
    obtain ⟨he, het, hbw⟩ := ih ha.2.2
    rw [isDiwalk_cons]
    exact ⟨he, het, ⟨ha.1, ha.2.1, hbw⟩⟩

/-- Appending a single edge appends its head to `diwalkVertices`. -/
theorem diwalkVertices_append_singleton {G : Graph} {F : Finset (Fin G.edges.length)}
    {u : ℕ} {a : List (Fin G.edges.length)} {e : Fin G.edges.length}
    (ha : IsDiwalk G F u (G.edges[e]).1 a) :
    diwalkVertices G u (a ++ [e]) = diwalkVertices G u a ++ [(G.edges[e]).2] := by
  induction a generalizing u with
  | nil =>
    rw [isDiwalk_nil] at ha
    subst ha
    simp [diwalkVertices_nil, diwalkVertices_cons]
  | cons b bs ih =>
    rw [isDiwalk_cons] at ha
    rw [List.cons_append, diwalkVertices_cons, diwalkVertices_cons, List.cons_append, ih ha.2.2]

/-- Converting a directed walk to an undirected dart walk (every edge traversed forward). -/
def diwalkToUWalk {G : Graph} (p : List (Fin G.edges.length)) : List (Dart G) :=
  p.map fun e => (e, false)

/-- `diwalkToUWalk` preserves walk validity and exact vertex sequence. -/
theorem IsDiwalk.toUWalk {G : Graph} {F : Finset (Fin G.edges.length)} {u v : ℕ}
    {p : List (Fin G.edges.length)} (hp : IsDiwalk G F u v p) :
    IsUWalk G F u v (diwalkToUWalk p) ∧
      uwalkVertices G u (diwalkToUWalk p) = diwalkVertices G u p := by
  induction p generalizing u with
  | nil =>
    rw [isDiwalk_nil] at hp
    exact ⟨by simp [diwalkToUWalk, hp], by simp [diwalkToUWalk]⟩
  | cons e es ih =>
    rw [isDiwalk_cons] at hp
    rcases hp with ⟨he, hsrc, hrest⟩
    let d : Dart G := (e, false)
    have hve := Dart.edge_eq_vertices (G := G) e
    have h1 : d.vertex = (G.edges[e]).1 := (congrArg Prod.fst hve).symm
    have h2 : d.reverse.vertex = (G.edges[e]).2 := (congrArg Prod.snd hve).symm
    obtain ⟨hw, hv⟩ := ih hrest
    refine ⟨?_, ?_⟩
    · rw [diwalkToUWalk, List.map_cons, isUWalk_cons]
      exact ⟨he, h1.trans hsrc, h2.symm ▸ hw⟩
    · simp only [diwalkToUWalk, List.map_cons, uwalkVertices_cons, diwalkVertices_cons]
      exact congrArg (u :: ·) (h2.symm ▸ hv)

/-- A simple dipath maps via `diwalkToUWalk` to a simple undirected path. -/
theorem IsDipath.toUPath {G : Graph} {F : Finset (Fin G.edges.length)} {u v : ℕ}
    {p : List (Fin G.edges.length)} (hp : IsDipath G F u v p) :
    IsUPath G F u v (diwalkToUWalk p) :=
  IsUPath.mk hp.isDiwalk.toUWalk.1 (hp.isDiwalk.toUWalk.2.symm ▸ hp.nodup_vertices)

/-! ### Multi-Source and Single-Source Shortest-Path (BFS) Arborescences -/

/-- Existence of pairwise vertex-disjoint shortest-path (BFS) arborescences rooted at `roots`:
they cover every vertex reachable from `roots`, and every root-to-`v` dipath in `A r` has cost
equal to `distFromSet G c roots v` (and hence also `dist G c r v`). -/
theorem exists_multiSource_bfs_arborescences {G : Graph} (hG : ValidGraph G)
    {c : Fin G.edges.length → ℝ} (hc : ∀ e, 0 ≤ c e)
    (roots : Finset ℕ) (hroots : ∀ r ∈ roots, r ∈ G.vertices) :
    ∃ A : ∀ r ∈ roots, PartialArborescence G r,
      (∀ r₁ (h₁ : r₁ ∈ roots) r₂ (h₂ : r₂ ∈ roots), r₁ ≠ r₂ →
        Disjoint (A r₁ h₁).verts (A r₂ h₂).verts) ∧
      (∀ v ∈ G.vertices, (∃ r ∈ roots, Reachable G Finset.univ r v) →
        ∃ r, ∃ hr : r ∈ roots, v ∈ (A r hr).verts) ∧
      (∀ r (hr : r ∈ roots), ∀ v ∈ (A r hr).verts, ∀ p : List (Fin G.edges.length),
        IsDipath G (A r hr).edges r v p →
          (walkCost c p : WithTop ℝ) = distFromSet G c roots v ∧
            (walkCost c p : WithTop ℝ) = dist G c r v) := by
  classical
  let Rset : Finset ℕ := (vertexFinset G).filter fun v =>
    ∃ r ∈ roots, Reachable G Finset.univ r v
  have hdist_root : ∀ r ∈ roots, distFromSet G c roots r = (0 : ℝ) := by
    intro r hr
    obtain ⟨u, -, hdu⟩ := exists_mem_distFromSet_eq (G := G) (c := c) ⟨r, hr⟩ r
    apply le_antisymm
    · exact (distFromSet_le hr).trans_eq (dist_self hc r)
    · rw [hdu]; exact dist_nonneg hc u r
  have hop_ex : ∀ v ∈ Rset, ∃ k : ℕ, ∃ r ∈ roots, ∃ p : List (Fin G.edges.length),
      IsDiwalk G Finset.univ r v p ∧ (walkCost c p : WithTop ℝ) = distFromSet G c roots v ∧
        p.length = k := by
    intro v hv
    obtain ⟨r₀, hr₀, hreach₀⟩ := (Finset.mem_filter.mp hv).2
    have hne : roots.Nonempty := ⟨r₀, hr₀⟩
    obtain ⟨r, hr, hdeq⟩ := exists_mem_distFromSet_eq (G := G) (c := c) hne v
    have hreach : Reachable G Finset.univ r v := by
      rw [← dist_ne_top_iff_reachable, ← hdeq, distFromSet_ne_top_iff]
      exact ⟨r₀, hr₀, hreach₀⟩
    obtain ⟨p, hp, hpcost, -⟩ := exists_min_dipath_of_reachable hc hreach
    exact ⟨p.length, r, hr, p, hp.isDiwalk, hpcost.trans hdeq.symm, rfl⟩
  let minHop : ℕ → ℕ := fun v => if hv : v ∈ Rset then Nat.find (hop_ex v hv) else 0
  have minHop_root : ∀ r ∈ roots, minHop r = 0 := by
    intro r hr
    have hrR : r ∈ Rset :=
      Finset.mem_filter.mpr ⟨mem_vertexFinset.mpr (hroots r hr), r, hr, Reachable.refl _ _ _⟩
    simp only [minHop, hrR, ↓reduceDIte]
    exact Nat.eq_zero_of_le_zero
      (Nat.find_min' (hop_ex r hrR)
        ⟨r, hr, [], by rw [isDiwalk_nil], by simp [hdist_root r hr], rfl⟩)
  have parent_ex : ∀ v, v ∈ Rset ∧ v ∉ roots →
      ∃ e : Fin G.edges.length, (G.edges[e]).2 = v ∧ (G.edges[e]).1 ∈ Rset ∧
        minHop (G.edges[e]).1 < minHop v ∧
        distFromSet G c roots (G.edges[e]).1 + (c e : WithTop ℝ) = distFromSet G c roots v := by
    intro v ⟨hvR, hvNotR⟩
    obtain ⟨r, hr, p, hp, hpcost, hplen⟩ := Nat.find_spec (hop_ex v hvR)
    have hmin_v : minHop v = p.length := by simp [minHop, hvR, hplen]
    cases hrev : p.reverse with
    | nil =>
      have hp0 : p = [] := List.reverse_eq_nil_iff.mp hrev
      subst hp0
      rw [isDiwalk_nil] at hp
      exact (hvNotR (hp ▸ hr)).elim
    | cons e rs =>
      have hpeq : p = rs.reverse ++ [e] := by
        have := congrArg List.reverse hrev
        simpa using this
      rw [hpeq] at hp
      obtain ⟨-, het, hpref⟩ := isDiwalk_append_singleton hp
      have huR : (G.edges[e]).1 ∈ Rset :=
        Finset.mem_filter.mpr
          ⟨mem_vertexFinset.mpr (hG.endpoints_mem e).1, r, hr, Reachable.of_isDiwalk hpref⟩
      have hcost_split : walkCost c p = walkCost c rs.reverse + c e := by
        rw [hpeq, walkCost_append, walkCost_cons, walkCost_nil, add_zero]
      have hdu_eq : (walkCost c rs.reverse : WithTop ℝ) = distFromSet G c roots (G.edges[e]).1 := by
        apply le_antisymm
        · obtain ⟨r', hr', hdeq'⟩ := exists_mem_distFromSet_eq (G := G) (c := c) ⟨r, hr⟩
            (G.edges[e]).1
          have hr'u : Reachable G Finset.univ r' (G.edges[e]).1 := by
            rw [← dist_ne_top_iff_reachable, ← hdeq', distFromSet_ne_top_iff]
            exact ⟨r, hr, Reachable.of_isDiwalk hpref⟩
          obtain ⟨q, hq, hqcost, -⟩ := exists_min_dipath_of_reachable hc hr'u
          have hew : IsDiwalk G Finset.univ (G.edges[e]).1 v [e] := by
            rw [isDiwalk_cons, isDiwalk_nil]; exact ⟨Finset.mem_univ e, rfl, het⟩
          have hqv : IsDiwalk G Finset.univ r' v (q ++ [e]) := hq.isDiwalk.append hew
          have hle1 : distFromSet G c roots v ≤ (walkCost c (q ++ [e]) : WithTop ℝ) :=
            (distFromSet_le hr').trans (dist_le_walkCost hc hqv)
          rw [← hpcost, hcost_split, walkCost_append, walkCost_cons, walkCost_nil, add_zero] at hle1
          have hle2 : walkCost c rs.reverse + c e ≤ walkCost c q + c e :=
            WithTop.coe_le_coe.mp hle1
          rw [hdeq', ← hqcost]
          exact WithTop.coe_le_coe.mpr (by linarith)
        · exact (distFromSet_le hr).trans (dist_le_walkCost hc hpref)
      have hhu : minHop (G.edges[e]).1 ≤ rs.reverse.length := by
        simp only [minHop, huR, ↓reduceDIte]
        exact Nat.find_min' (hop_ex _ huR) ⟨r, hr, rs.reverse, hpref, hdu_eq, rfl⟩
      have hlt : rs.reverse.length < p.length := by rw [hpeq]; simp
      refine ⟨e, het, huR, by omega, ?_⟩
      rw [← hdu_eq, ← WithTop.coe_add, ← hcost_split, hpcost]
  let nonRootR : Finset ℕ := Rset \ roots
  let parEdge : ∀ v ∈ nonRootR, Fin G.edges.length := fun v hv =>
    Classical.choose (parent_ex v (Finset.mem_sdiff.mp hv))
  have parEdge_spec : ∀ v (hv : v ∈ nonRootR),
      (G.edges[parEdge v hv]).2 = v ∧ (G.edges[parEdge v hv]).1 ∈ Rset ∧
        minHop (G.edges[parEdge v hv]).1 < minHop v ∧
        distFromSet G c roots (G.edges[parEdge v hv]).1 + (c (parEdge v hv) : WithTop ℝ) =
          distFromSet G c roots v :=
    fun v hv => Classical.choose_spec (parent_ex v (Finset.mem_sdiff.mp hv))
  -- Iterate parent step `minHop v` times to compute the unique root of `v ∈ Rset`.
  let step : ℕ → ℕ := fun v =>
    if hv : v ∈ nonRootR then (G.edges[parEdge v hv]).1 else v
  have step_root : ∀ r ∈ roots, step r = r := by
    intro r hr
    have hnot : r ∉ nonRootR := fun h => (Finset.mem_sdiff.mp h).2 hr
    simp [step, hnot]
  have step_iter_root : ∀ (k r : ℕ), r ∈ roots → (step^[k]) r = r := by
    intro k r hr
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply, step_root r hr, ih]
  have step_iter_eq : ∀ (k₁ k₂ v : ℕ), v ∈ Rset → minHop v ≤ k₁ → minHop v ≤ k₂ →
      (step^[k₁]) v = (step^[k₂]) v := by
    intro k₁
    induction k₁ with
    | zero =>
      intro k₂ v hv h1 h2
      by_cases hvr : v ∈ roots
      · simp [step_iter_root k₂ v hvr]
      · have hspec := parEdge_spec v (Finset.mem_sdiff.mpr ⟨hv, hvr⟩)
        omega
    | succ k₁ ih =>
      intro k₂ v hv h1 h2
      by_cases hvr : v ∈ roots
      · rw [step_iter_root (k₁ + 1) v hvr, step_iter_root k₂ v hvr]
      · have hvnr : v ∈ nonRootR := Finset.mem_sdiff.mpr ⟨hv, hvr⟩
        have hspec := parEdge_spec v hvnr
        cases k₂ with
        | zero => omega
        | succ k₂' =>
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
          have hs : step v = (G.edges[parEdge v hvnr]).1 := by simp [step, hvnr]
          rw [hs]
          exact ih k₂' _ hspec.2.1 (by omega) (by omega)
  let rootOf : ℕ → ℕ := fun v => (step^[minHop v]) v
  have rootOf_root : ∀ r ∈ roots, rootOf r = r := by
    intro r hr
    simp [rootOf, minHop_root r hr]
  have rootOf_step : ∀ v (hv : v ∈ nonRootR),
      rootOf v = rootOf (G.edges[parEdge v hv]).1 := by
    intro v hv
    have hspec := parEdge_spec v hv
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : minHop v ≠ 0)
    dsimp only [rootOf]
    rw [hk, Function.iterate_succ_apply]
    have hs : step v = (G.edges[parEdge v hv]).1 := by simp [step, hv]
    rw [hs]
    exact step_iter_eq k (minHop (G.edges[parEdge v hv]).1) _ hspec.2.1 (by omega) le_rfl
  have rootOf_mem : ∀ v ∈ Rset, rootOf v ∈ roots := by
    intro v hv
    induction hhv : minHop v using Nat.strong_induction_on generalizing v with
    | ind k ih =>
      by_cases hvr : v ∈ roots
      · rw [rootOf_root v hvr]; exact hvr
      · have hvnr : v ∈ nonRootR := Finset.mem_sdiff.mpr ⟨hv, hvr⟩
        have hspec := parEdge_spec v hvnr
        rw [rootOf_step v hvnr]
        exact ih _ (hhv ▸ hspec.2.2.1) _ hspec.2.1 rfl
  let Vcomp (r : ℕ) : Finset ℕ := Rset.filter fun v => rootOf v = r
  let Ecomp (r : ℕ) : Finset (Fin G.edges.length) :=
    (nonRootR.filter fun v => rootOf v = r).attach.image fun x =>
      parEdge x.1 (Finset.mem_filter.mp x.2).1
  have hreach_opt : ∀ r ∈ roots, ∀ v ∈ Vcomp r,
      ∃ p : List (Fin G.edges.length),
        IsDiwalk G (Ecomp r) r v p ∧ (walkCost c p : WithTop ℝ) = distFromSet G c roots v := by
    intro r hr v hv
    induction hhv : minHop v using Nat.strong_induction_on generalizing v with
    | ind k ih =>
      rcases Finset.mem_filter.mp hv with ⟨hvR, hvroot⟩
      by_cases hvr : v ∈ roots
      · have heq : v = r := (rootOf_root v hvr).symm.trans hvroot
        subst heq
        exact ⟨[], by rw [isDiwalk_nil], by simp [hdist_root v hvr]⟩
      · have hvnr : v ∈ nonRootR := Finset.mem_sdiff.mpr ⟨hvR, hvr⟩
        have hspec := parEdge_spec v hvnr
        let u := (G.edges[parEdge v hvnr]).1
        have huroot : rootOf u = r := (rootOf_step v hvnr).symm.trans hvroot
        have huV : u ∈ Vcomp r := Finset.mem_filter.mpr ⟨hspec.2.1, huroot⟩
        obtain ⟨p, hp, hpcost⟩ := ih _ (hhv ▸ hspec.2.2.1) u huV rfl
        have heE : parEdge v hvnr ∈ Ecomp r :=
          Finset.mem_image.mpr
            ⟨⟨v, Finset.mem_filter.mpr ⟨hvnr, hvroot⟩⟩, Finset.mem_attach _ _, rfl⟩
        have hew : IsDiwalk G (Ecomp r) u v [parEdge v hvnr] := by
          rw [isDiwalk_cons, isDiwalk_nil]; exact ⟨heE, rfl, hspec.1⟩
        refine ⟨p ++ [parEdge v hvnr], hp.append hew, ?_⟩
        rw [walkCost_append, walkCost_cons, walkCost_nil, add_zero, WithTop.coe_add, hpcost]
        exact hspec.2.2.2
  let A : ∀ r ∈ roots, PartialArborescence G r := fun r hr =>
    { verts := Vcomp r
      edges := Ecomp r
      verts_sub := fun v hv =>
        mem_vertexFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
      root_mem := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨mem_vertexFinset.mpr (hroots r hr), r, hr, Reachable.refl _ _ _⟩,
          rootOf_root r hr⟩
      edges_in := fun e he => by
        obtain ⟨⟨v, hv⟩, -, rfl⟩ := Finset.mem_image.mp he
        rcases Finset.mem_filter.mp hv with ⟨hvnr, hvroot⟩
        have hspec := parEdge_spec v hvnr
        refine ⟨Finset.mem_filter.mpr ⟨hspec.2.1, (rootOf_step v hvnr).symm.trans hvroot⟩, ?_⟩
        rw [hspec.1]
        exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hvnr).1, hvroot⟩
      root_indeg_zero := fun e he => by
        obtain ⟨⟨v, hv⟩, -, rfl⟩ := Finset.mem_image.mp he
        rcases Finset.mem_filter.mp hv with ⟨hvnr, -⟩
        rw [(parEdge_spec v hvnr).1]
        intro hvr
        exact (Finset.mem_sdiff.mp hvnr).2 (hvr ▸ hr)
      indeg_one := fun v hv hvr => by
        rcases Finset.mem_filter.mp hv with ⟨hvR, hvroot⟩
        have hvnotR : v ∉ roots := fun hmem => hvr ((rootOf_root v hmem).symm.trans hvroot)
        have hvnr : v ∈ nonRootR := Finset.mem_sdiff.mpr ⟨hvR, hvnotR⟩
        refine ⟨parEdge v hvnr,
          ⟨Finset.mem_image.mpr
            ⟨⟨v, Finset.mem_filter.mpr ⟨hvnr, hvroot⟩⟩, Finset.mem_attach _ _, rfl⟩,
            (parEdge_spec v hvnr).1⟩, ?_⟩
        intro e ⟨he, het⟩
        obtain ⟨⟨w, hw⟩, -, rfl⟩ := Finset.mem_image.mp he
        have hwv : w = v := (parEdge_spec w (Finset.mem_filter.mp hw).1).1.symm.trans het
        subst hwv
        rfl
      reachable := fun v hv => by
        obtain ⟨p, hp, -⟩ := hreach_opt r hr v hv
        exact Reachable.of_isDiwalk hp }
  refine ⟨A, ?_, ?_, ?_⟩
  · intro r₁ _ r₂ _ hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact hne ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2)
  · intro v hv hreach
    have hvR : v ∈ Rset := Finset.mem_filter.mpr ⟨mem_vertexFinset.mpr hv, hreach⟩
    exact ⟨rootOf v, rootOf_mem v hvR, Finset.mem_filter.mpr ⟨hvR, rfl⟩⟩
  · intro r hr v hv p hp
    obtain ⟨q, hq, hqcost⟩ := hreach_opt r hr v hv
    obtain ⟨q', hq'dip, -, -, hq'le⟩ := exists_isDipath_le_cost_of_isDiwalk hc hq
    have hpeq : p = q' := (A r hr).dipath_unique hp hq'dip
    subst hpeq
    have hle1 : distFromSet G c roots v ≤ dist G c r v := distFromSet_le hr
    have hle2 : dist G c r v ≤ (walkCost c p : WithTop ℝ) := dist_le_walkCost hc hp.isDiwalk
    have hle3 : (walkCost c p : WithTop ℝ) ≤ distFromSet G c roots v :=
      (WithTop.coe_le_coe.mpr hq'le).trans_eq hqcost
    exact ⟨le_antisymm hle3 (hle1.trans hle2), le_antisymm (hle3.trans hle1) hle2⟩

/-- Existence of a single-root shortest-path (BFS) arborescence `B` rooted at `r ∈ G.vertices`. -/
theorem exists_isBFSArborescence {G : Graph} (hG : ValidGraph G)
    {c : Fin G.edges.length → ℝ} (hc : ∀ e, 0 ≤ c e) {r : ℕ} (hr : r ∈ G.vertices) :
    ∃ B : PartialArborescence G r, IsBFSArborescence G c r B := by
  obtain ⟨A, -, hcov, hopt⟩ := exists_multiSource_bfs_arborescences hG hc {r}
    (fun u hu => by rw [Finset.mem_singleton.mp hu]; exact hr)
  refine ⟨A r (Finset.mem_singleton_self r), IsBFSArborescence.mk ?_ ?_⟩
  · intro v hv hreach
    obtain ⟨r', hr', hvA⟩ := hcov v hv ⟨r, Finset.mem_singleton_self r, hreach⟩
    have hr'eq : r' = r := Finset.mem_singleton.mp hr'
    subst hr'eq
    exact hvA
  · intro v hv p hp
    exact (hopt r (Finset.mem_singleton_self r) v hv p hp).2

/-! ### Sub-Arborescences Spanned by Marked Vertices -/

/-- The unique simple dipath in a partial arborescence `B` from its root `r` to `v ∈ B.verts`. -/
noncomputable def PartialArborescence.dipath {G : Graph} {r : ℕ} (B : PartialArborescence G r)
    (v : ℕ) (hv : v ∈ B.verts) : List (Fin G.edges.length) :=
  Classical.choose (reachable_iff_exists_isDipath.mp (B.reachable v hv))

/-- `B.dipath v hv` is a simple dipath in `B.edges` from `r` to `v`. -/
theorem PartialArborescence.dipath_isDipath {G : Graph} {r : ℕ} (B : PartialArborescence G r)
    (v : ℕ) (hv : v ∈ B.verts) : IsDipath G B.edges r v (B.dipath v hv) :=
  Classical.choose_spec (reachable_iff_exists_isDipath.mp (B.reachable v hv))

/-- Any simple dipath in `B` from `r` to `v` equals `B.dipath v hv`. -/
theorem PartialArborescence.dipath_eq_of_isDipath {G : Graph} {r : ℕ} (B : PartialArborescence G r)
    {v : ℕ} (hv : v ∈ B.verts) {p : List (Fin G.edges.length)} (hp : IsDipath G B.edges r v p) :
    p = B.dipath v hv :=
  B.dipath_unique hp (B.dipath_isDipath v hv)

/-- The sub-arborescence of `B` spanned by the root-to-`m` dipaths for all marked vertices `m ∈ M`.
-/
noncomputable def PartialArborescence.subArborescence {G : Graph} {r : ℕ}
    (B : PartialArborescence G r) (M : Finset ℕ) (hM : ∀ m ∈ M, m ∈ B.verts) :
    PartialArborescence G r :=
  let Vsub : Finset ℕ :=
    insert r (M.attach.biUnion fun m => (diwalkVertices G r (B.dipath m.1 (hM m.1 m.2))).toFinset)
  let Esub : Finset (Fin G.edges.length) :=
    M.attach.biUnion fun m => (B.dipath m.1 (hM m.1 m.2)).toFinset
  have hEsub : Esub ⊆ B.edges := by
    intro e he
    obtain ⟨m, -, hem⟩ := Finset.mem_biUnion.mp he
    exact (B.dipath_isDipath m.1 (hM m.1 m.2)).isDiwalk.mem_edges (List.mem_toFinset.mp hem)
  have hVsub : Vsub ⊆ B.verts := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact B.root_mem
    · obtain ⟨m, -, hvm⟩ := Finset.mem_biUnion.mp hv'
      have hwalk := (B.dipath_isDipath m.1 (hM m.1 m.2)).isDiwalk
      obtain ⟨p₁, -, -, hp₁, -⟩ := hwalk.split_at_vertex (List.mem_toFinset.mp hvm)
      cases hrev : p₁.reverse with
      | nil =>
        have hp₁0 : p₁ = [] := List.reverse_eq_nil_iff.mp hrev
        subst hp₁0
        rw [isDiwalk_nil] at hp₁
        exact hp₁ ▸ B.root_mem
      | cons e rs =>
        have hpeq : p₁ = rs.reverse ++ [e] := by
          have := congrArg List.reverse hrev
          simpa using this
        rw [hpeq] at hp₁
        obtain ⟨heB, het, -⟩ := isDiwalk_append_singleton hp₁
        exact het ▸ (B.edges_in e heB).2
  have hprefix_in : ∀ v ∈ Vsub, v ≠ r →
      ∃ p₁ : List (Fin G.edges.length), IsDipath G Esub r v p₁ ∧ p₁ ≠ [] := by
    intro v hv hvr
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact (hvr rfl).elim
    · obtain ⟨m, -, hvm⟩ := Finset.mem_biUnion.mp hv'
      have hdip := B.dipath_isDipath m.1 (hM m.1 m.2)
      obtain ⟨p₁, p₂, heq, hp₁, hp₂⟩ := hdip.isDiwalk.split_at_vertex (List.mem_toFinset.mp hvm)
      have hp₁_ne : p₁ ≠ [] := by
        intro hnil
        subst hnil
        rw [isDiwalk_nil] at hp₁
        exact hvr hp₁.symm
      have hp₁_E : IsDiwalk G Esub r v p₁ := by
        have hgen : ∀ (a : ℕ) (l : List (Fin G.edges.length)),
            IsDiwalk G B.edges a v l → (∀ e ∈ l, e ∈ B.dipath m.1 (hM m.1 m.2)) →
            IsDiwalk G Esub a v l := by
          intro a l hl hsub
          induction l generalizing a with
          | nil =>
            rw [isDiwalk_nil] at hl ⊢
            exact hl
          | cons e es ih =>
            rw [isDiwalk_cons] at hl ⊢
            refine ⟨Finset.mem_biUnion.mpr ⟨m, Finset.mem_attach _ _,
              List.mem_toFinset.mpr (hsub e List.mem_cons_self)⟩, hl.2.1,
              ih _ hl.2.2 fun a ha => hsub a (List.mem_cons_of_mem e ha)⟩
        exact hgen r p₁ hp₁ fun e he => by rw [heq, List.mem_append]; exact Or.inl he
      have hnd : (diwalkVertices G r p₁).Nodup := by
        have hnd_all := hdip.nodup_vertices
        have hsublist : ∀ (a : ℕ) (l : List (Fin G.edges.length)),
            IsDiwalk G B.edges a v l →
            diwalkVertices G a l <+ diwalkVertices G a (l ++ p₂) := by
          intro a l hl
          induction l generalizing a with
          | nil =>
            rw [isDiwalk_nil] at hl; subst hl
            cases p₂ <;> simp [diwalkVertices_nil, diwalkVertices_cons]
          | cons e es ih =>
            rw [isDiwalk_cons] at hl
            rw [List.cons_append, diwalkVertices_cons, diwalkVertices_cons]
            exact (ih _ hl.2.2).cons_cons a
        rw [heq] at hnd_all
        exact hnd_all.sublist (hsublist r p₁ hp₁)
      exact ⟨p₁, IsDipath.mk hp₁_E hnd, hp₁_ne⟩
  { verts := Vsub
    edges := Esub
    verts_sub := fun v hv => B.verts_sub v (hVsub hv)
    root_mem := Finset.mem_insert_self r _
    edges_in := fun e he => by
      obtain ⟨m, -, hem⟩ := Finset.mem_biUnion.mp he
      have hwalk := (B.dipath_isDipath m.1 (hM m.1 m.2)).isDiwalk
      have hends : ∀ (a : ℕ) (l : List (Fin G.edges.length)),
          IsDiwalk G B.edges a m.1 l → e ∈ l →
          (G.edges[e]).1 ∈ diwalkVertices G a l ∧ (G.edges[e]).2 ∈ diwalkVertices G a l := by
        intro a l hl hmem
        induction l generalizing a with
        | nil => cases hmem
        | cons x xs ih =>
          rw [isDiwalk_cons] at hl
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact ⟨hl.2.1 ▸ start_mem_diwalkVertices G _ _,
              (by rw [diwalkVertices_cons]
                  exact List.mem_cons_of_mem a (start_mem_diwalkVertices G _ _))⟩
          · obtain ⟨h1, h2⟩ := ih _ hl.2.2 hmem'
            rw [diwalkVertices_cons]
            exact ⟨List.mem_cons_of_mem a h1, List.mem_cons_of_mem a h2⟩
      obtain ⟨h1, h2⟩ := hends r _ hwalk (List.mem_toFinset.mp hem)
      exact ⟨Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨m, Finset.mem_attach _ _,
          List.mem_toFinset.mpr h1⟩),
        Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨m, Finset.mem_attach _ _,
          List.mem_toFinset.mpr h2⟩)⟩
    root_indeg_zero := fun e he => B.root_indeg_zero e (hEsub he)
    indeg_one := fun v hv hvr => by
      obtain ⟨p₁, hp₁, hp₁_ne⟩ := hprefix_in v hv hvr
      cases hrev : p₁.reverse with
      | nil => exact (hp₁_ne (List.reverse_eq_nil_iff.mp hrev)).elim
      | cons e rs =>
        have hpeq : p₁ = rs.reverse ++ [e] := by
          have := congrArg List.reverse hrev
          simpa using this
        have hw := hp₁.isDiwalk
        rw [hpeq] at hw
        obtain ⟨heE, het, -⟩ := isDiwalk_append_singleton hw
        refine ⟨e, ⟨heE, het⟩, fun e' ⟨he'E, he't⟩ => ?_⟩
        obtain ⟨e₀, -, huniq⟩ := B.indeg_one v (hVsub hv) hvr
        exact (huniq e' ⟨hEsub he'E, he't⟩).trans (huniq e ⟨hEsub heE, het⟩).symm
    reachable := fun v hv => by
      by_cases hvr : v = r
      · subst hvr; exact Reachable.refl _ _ _
      · obtain ⟨p₁, hp₁, -⟩ := hprefix_in v hv hvr
        exact Reachable.of_isDiwalk hp₁.isDiwalk }

/-- Vertex set of `B.subArborescence M hM`. -/
theorem PartialArborescence.subArborescence_verts {G : Graph} {r : ℕ}
    (B : PartialArborescence G r) (M : Finset ℕ) (hM : ∀ m ∈ M, m ∈ B.verts) :
    (B.subArborescence M hM).verts =
      insert r (M.attach.biUnion fun m =>
        (diwalkVertices G r (B.dipath m.1 (hM m.1 m.2))).toFinset) := by rfl

/-- Edge set of `B.subArborescence M hM`. -/
theorem PartialArborescence.subArborescence_edges {G : Graph} {r : ℕ}
    (B : PartialArborescence G r) (M : Finset ℕ) (hM : ∀ m ∈ M, m ∈ B.verts) :
    (B.subArborescence M hM).edges =
      M.attach.biUnion fun m => (B.dipath m.1 (hM m.1 m.2)).toFinset := by rfl

/-- Every vertex of `B.subArborescence M hM` belongs to `B.verts`, and every edge belongs to
`B.edges`. -/
theorem PartialArborescence.subArborescence_subset {G : Graph} {r : ℕ}
    (B : PartialArborescence G r) (M : Finset ℕ) (hM : ∀ m ∈ M, m ∈ B.verts) :
    (B.subArborescence M hM).verts ⊆ B.verts ∧ (B.subArborescence M hM).edges ⊆ B.edges := by
  refine ⟨?_, ?_⟩
  · intro v hv
    rw [B.subArborescence_verts] at hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact B.root_mem
    · obtain ⟨m, -, hvm⟩ := Finset.mem_biUnion.mp hv'
      have hwalk := (B.dipath_isDipath m.1 (hM m.1 m.2)).isDiwalk
      obtain ⟨p₁, -, -, hp₁, -⟩ := hwalk.split_at_vertex (List.mem_toFinset.mp hvm)
      cases hrev : p₁.reverse with
      | nil =>
        have hp₁0 : p₁ = [] := List.reverse_eq_nil_iff.mp hrev
        subst hp₁0; rw [isDiwalk_nil] at hp₁; exact hp₁ ▸ B.root_mem
      | cons e rs =>
        have hpeq : p₁ = rs.reverse ++ [e] := by
          have := congrArg List.reverse hrev; simpa using this
        rw [hpeq] at hp₁
        obtain ⟨heB, het, -⟩ := isDiwalk_append_singleton hp₁
        exact het ▸ (B.edges_in e heB).2
  · intro e he
    rw [B.subArborescence_edges] at he
    obtain ⟨m, -, hem⟩ := Finset.mem_biUnion.mp he
    exact (B.dipath_isDipath m.1 (hM m.1 m.2)).isDiwalk.mem_edges (List.mem_toFinset.mp hem)

/-- Cost of `B.subArborescence M hM` is at most the sum of the dipath costs to vertices in `M`. -/
theorem PartialArborescence.edgeSetCost_subArborescence_le {G : Graph} {r : ℕ}
    (B : PartialArborescence G r) {c : Fin G.edges.length → ℝ} (hc : ∀ e, 0 ≤ c e)
    (M : Finset ℕ) (hM : ∀ m ∈ M, m ∈ B.verts) :
    edgeSetCost c (B.subArborescence M hM).edges ≤
      ∑ m ∈ M.attach, walkCost c (B.dipath m.1 (hM m.1 m.2)) := by
  rw [B.subArborescence_edges]
  have hgen : ∀ (S : Finset {m // m ∈ M}),
      edgeSetCost c (S.biUnion fun m => (B.dipath m.1 (hM m.1 m.2)).toFinset) ≤
        ∑ m ∈ S, walkCost c (B.dipath m.1 (hM m.1 m.2)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert m S' hm ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hm]
      have h1 := edgeSetCost_union_le hc (B.dipath m.1 (hM m.1 m.2)).toFinset
        (S'.biUnion fun x => (B.dipath x.1 (hM x.1 x.2)).toFinset)
      have h2 := (B.dipath_isDipath m.1 (hM m.1 m.2)).walkCost_eq_edgeSetCost (c := c)
      linarith
  exact hgen M.attach

/-! ### Corollary 4: Directed Three-Path Planar Separator -/

/-- **Corollary 4**:
Let `G` be a valid planar multidigraph with non-negative edge costs `c` and non-negative vertex
weights `w` such that every vertex of `G` is reachable from `r ∈ G.vertices`. Then there exist
three shortest dipaths `P₁, P₂, P₃` starting at `r` (spanning a partial arborescence `T` rooted at
`r`) such that every weakly connected component of `G \ (P₁ ∪ P₂ ∪ P₃)` has weight at most half
the total vertex weight of `G`. -/
theorem directed_separator {G : Graph} (hG : ValidGraph G) (hP : IsPlanar G)
    {c : Fin G.edges.length → ℝ} (hc : ∀ e, 0 ≤ c e)
    {r : ℕ} (hr : r ∈ G.vertices) (hreach : ∀ v ∈ G.vertices, Reachable G Finset.univ r v)
    {w : ℕ → ℝ} (hw : ∀ v, 0 ≤ w v) :
    ∃ (v₁ v₂ v₃ : ℕ) (P₁ P₂ P₃ : List (Fin G.edges.length)) (T : PartialArborescence G r),
      v₁ ∈ G.vertices ∧ v₂ ∈ G.vertices ∧ v₃ ∈ G.vertices ∧
      IsDipath G T.edges r v₁ P₁ ∧ IsDipath G T.edges r v₂ P₂ ∧ IsDipath G T.edges r v₃ P₃ ∧
      (walkCost c P₁ : WithTop ℝ) = dist G c r v₁ ∧
      (walkCost c P₂ : WithTop ℝ) = dist G c r v₂ ∧
      (walkCost c P₃ : WithTop ℝ) = dist G c r v₃ ∧
      T.verts = (diwalkVertices G r P₁).toFinset ∪ (diwalkVertices G r P₂).toFinset ∪
        (diwalkVertices G r P₃).toFinset ∧
      T.edges = P₁.toFinset ∪ P₂.toFinset ∪ P₃.toFinset ∧
      edgeSetCost c T.edges ≤ walkCost c P₁ + walkCost c P₂ + walkCost c P₃ ∧
      IsHalfWeightSeparator G w T.verts := by
  classical
  obtain ⟨B, hB⟩ := exists_isBFSArborescence hG hc hr
  have hspan : ∀ v ∈ G.vertices, v ∈ B.verts := fun v hv => hB.mem_verts hv (hreach v hv)
  let Tspan : SpanningTree G r := B.toSpanningTree hG hspan
  obtain ⟨v₁, hv₁, v₂, hv₂, v₃, hv₃, hsep⟩ := thorup_planar_separator hG hP Tspan hw
  let P₁ := B.dipath v₁ (hspan v₁ hv₁)
  let P₂ := B.dipath v₂ (hspan v₂ hv₂)
  let P₃ := B.dipath v₃ (hspan v₃ hv₃)
  have hP₁ : IsDipath G B.edges r v₁ P₁ := B.dipath_isDipath v₁ (hspan v₁ hv₁)
  have hP₂ : IsDipath G B.edges r v₂ P₂ := B.dipath_isDipath v₂ (hspan v₂ hv₂)
  have hP₃ : IsDipath G B.edges r v₃ P₃ := B.dipath_isDipath v₃ (hspan v₃ hv₃)
  have htree_eq : ∀ (v : ℕ) (hv : v ∈ G.vertices),
      (diwalkVertices G r (B.dipath v (hspan v hv))).toFinset = treePathVerts Tspan r v := by
    intro v hv
    have hp := B.dipath_isDipath v (hspan v hv)
    have hup : IsUPath G Tspan.edges r v (diwalkToUWalk (B.dipath v (hspan v hv))) := by
      simpa [Tspan] using hp.toUPath
    rw [← Tspan.uwalkVertices_eq_treePathVerts Tspan.root_mem hv hup, hp.isDiwalk.toUWalk.2]
  let M : Finset ℕ := {v₁, v₂, v₃}
  have hM : ∀ m ∈ M, m ∈ B.verts := by
    intro m hm
    simp only [M, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hm1 | hm2 | hm3
    · exact hm1 ▸ hspan v₁ hv₁
    · exact hm2 ▸ hspan v₂ hv₂
    · exact hm3 ▸ hspan v₃ hv₃
  let T : PartialArborescence G r := B.subArborescence M hM
  have hTverts : T.verts = (diwalkVertices G r P₁).toFinset ∪ (diwalkVertices G r P₂).toFinset ∪
      (diwalkVertices G r P₃).toFinset := by
    rw [B.subArborescence_verts]
    ext x
    simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists,
      M, Finset.mem_singleton, Finset.mem_union]
    constructor
    · rintro (hxr | ⟨m, hm1 | hm2 | hm3, hm⟩)
      · exact Or.inl (Or.inl (List.mem_toFinset.mpr (hxr ▸ start_mem_diwalkVertices G r P₁)))
      · exact Or.inl (Or.inl (by simpa [P₁, hm1] using hm))
      · exact Or.inl (Or.inr (by simpa [P₂, hm2] using hm))
      · exact Or.inr (by simpa [P₃, hm3] using hm)
    · rintro ((hx | hx) | hx)
      · exact Or.inr ⟨v₁, Or.inl rfl, hx⟩
      · exact Or.inr ⟨v₂, Or.inr (Or.inl rfl), hx⟩
      · exact Or.inr ⟨v₃, Or.inr (Or.inr rfl), hx⟩
  have hTedges : T.edges = P₁.toFinset ∪ P₂.toFinset ∪ P₃.toFinset := by
    rw [B.subArborescence_edges]
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists,
      M, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
    constructor
    · rintro ⟨m, hm1 | hm2 | hm3, hm⟩
      · exact Or.inl (Or.inl (by simpa [P₁, hm1] using hm))
      · exact Or.inl (Or.inr (by simpa [P₂, hm2] using hm))
      · exact Or.inr (by simpa [P₃, hm3] using hm)
    · rintro ((he | he) | he)
      · exact ⟨v₁, Or.inl rfl, he⟩
      · exact ⟨v₂, Or.inr (Or.inl rfl), he⟩
      · exact ⟨v₃, Or.inr (Or.inr rfl), he⟩
  have hP_in_T : ∀ {v : ℕ} {p : List (Fin G.edges.length)},
      IsDipath G B.edges r v p → p.toFinset ⊆ T.edges → IsDipath G T.edges r v p := by
    intro v p hp hsub
    refine IsDipath.mk ?_ hp.nodup_vertices
    have hgen : ∀ (a : ℕ) (l : List (Fin G.edges.length)),
        IsDiwalk G B.edges a v l → (∀ e ∈ l, e ∈ T.edges) → IsDiwalk G T.edges a v l := by
      intro a l hl hle
      induction l generalizing a with
      | nil => rw [isDiwalk_nil] at hl ⊢; exact hl
      | cons e es ih =>
        rw [isDiwalk_cons] at hl ⊢
        exact ⟨hle e List.mem_cons_self, hl.2.1,
          ih _ hl.2.2 fun x hx => hle x (List.mem_cons_of_mem e hx)⟩
    exact hgen r p hp.isDiwalk fun e he => hsub (List.mem_toFinset.mpr he)
  have hcost : edgeSetCost c T.edges ≤ walkCost c P₁ + walkCost c P₂ + walkCost c P₃ := by
    rw [hTedges]
    have h1 := edgeSetCost_union_le hc (P₁.toFinset ∪ P₂.toFinset) P₃.toFinset
    have h2 := edgeSetCost_union_le hc P₁.toFinset P₂.toFinset
    rw [← hP₃.walkCost_eq_edgeSetCost] at h1
    rw [← hP₁.walkCost_eq_edgeSetCost, ← hP₂.walkCost_eq_edgeSetCost] at h2
    linarith
  have hsepT : IsHalfWeightSeparator G w T.verts := by
    rwa [hTverts, htree_eq v₁ hv₁, htree_eq v₂ hv₂, htree_eq v₃ hv₃]
  refine ⟨v₁, v₂, v₃, P₁, P₂, P₃, T, hv₁, hv₂, hv₃,
    hP_in_T hP₁ (hTedges ▸ Finset.subset_union_left.trans Finset.subset_union_left),
    hP_in_T hP₂ (hTedges ▸ Finset.subset_union_right.trans Finset.subset_union_left),
    hP_in_T hP₃ (hTedges ▸ Finset.subset_union_right),
    hB.dist_eq (hspan v₁ hv₁) hP₁, hB.dist_eq (hspan v₂ hv₂) hP₂, hB.dist_eq (hspan v₃ hv₃) hP₃,
    hTverts, hTedges, hcost, hsepT⟩

/-! ### Definition 9: Multi-Rooted Partial Arborescence -/

/-- **Definition 9**:
A multi-rooted partial arborescence `T = F ∪ (⋃_{r ∈ usedRoots} T_r)` in a digraph `G` with
designated roots `roots`: pairwise vertex-disjoint partial arborescences `T_r` rooted at active
roots `r ∈ usedRoots ⊆ roots`, plus connecting edges `F` disjoint from `⋃ E(T_r)` with endpoints
in `⋃ V(T_r)`, such that `T` is weakly connected and acyclic in the undirected sense. -/
structure MultiRootedPartialArborescence (G : Graph) (roots : Finset ℕ) where
  /-- Active roots participating in the multi-rooted partial arborescence. -/
  usedRoots : Finset ℕ
  /-- Every active root is one of the designated roots. -/
  usedRoots_sub : usedRoots ⊆ roots
  /-- At least one root participates. -/
  usedRoots_nonempty : usedRoots.Nonempty
  /-- Partial arborescence component rooted at each active root. -/
  comp : ∀ r ∈ usedRoots, PartialArborescence G r
  /-- Distinct components are vertex-disjoint. -/
  pairwise_disjoint : ∀ r₁ (h₁ : r₁ ∈ usedRoots) r₂ (h₂ : r₂ ∈ usedRoots),
    r₁ ≠ r₂ → Disjoint (comp r₁ h₁).verts (comp r₂ h₂).verts
  /-- Connecting edge subset `F` outside the arborescence edges. -/
  extraEdges : Finset (Fin G.edges.length)
  /-- `F` is disjoint from every component arborescence's edges. -/
  extraEdges_disjoint : ∀ r (hr : r ∈ usedRoots), Disjoint extraEdges (comp r hr).edges
  /-- Both endpoints of every edge in `F` lie in the union of the component vertex sets. -/
  extraEdges_in : ∀ e ∈ extraEdges,
    (G.edges[e]).1 ∈ usedRoots.attach.biUnion (fun x => (comp x.1 x.2).verts) ∧
    (G.edges[e]).2 ∈ usedRoots.attach.biUnion (fun x => (comp x.1 x.2).verts)
  /-- `T` is weakly connected on its vertex set. -/
  weakly_connected : ∀ u ∈ usedRoots.attach.biUnion (fun x => (comp x.1 x.2).verts),
    ∀ v ∈ usedRoots.attach.biUnion (fun x => (comp x.1 x.2).verts),
    WeaklyReachable G
      (extraEdges ∪ usedRoots.attach.biUnion (fun x => (comp x.1 x.2).edges)) u v
  /-- `T` has no undirected cycle (`VertexEven` edge subset supported in `T` is zero). -/
  acyclic : ∀ x : Fin G.edges.length → Bool,
    (∀ e, x e = true →
      e ∈ extraEdges ∪ usedRoots.attach.biUnion (fun x => (comp x.1 x.2).edges)) →
    G.VertexEven x → x = fun _ => false

/-- Vertex set `V(T) = ⋃_{r ∈ usedRoots} V(T_r)` of a multi-rooted partial arborescence. -/
def MultiRootedPartialArborescence.verts {G : Graph} {roots : Finset ℕ}
    (T : MultiRootedPartialArborescence G roots) : Finset ℕ :=
  T.usedRoots.attach.biUnion fun x => (T.comp x.1 x.2).verts

/-- Arborescence edge set `E(T) \ F = ⋃_{r ∈ usedRoots} E(T_r)`. -/
def MultiRootedPartialArborescence.arbEdges {G : Graph} {roots : Finset ℕ}
    (T : MultiRootedPartialArborescence G roots) : Finset (Fin G.edges.length) :=
  T.usedRoots.attach.biUnion fun x => (T.comp x.1 x.2).edges

/-- Full edge set `E(T) = F ∪ (E(T) \ F)`. -/
def MultiRootedPartialArborescence.allEdges {G : Graph} {roots : Finset ℕ}
    (T : MultiRootedPartialArborescence G roots) : Finset (Fin G.edges.length) :=
  T.extraEdges ∪ T.arbEdges

/-- Characterization of membership in `T.verts`. -/
theorem MultiRootedPartialArborescence.mem_verts_iff {G : Graph} {roots : Finset ℕ}
    (T : MultiRootedPartialArborescence G roots) {v : ℕ} :
    v ∈ T.verts ↔ ∃ r, ∃ hr : r ∈ T.usedRoots, v ∈ (T.comp r hr).verts := by
  simp [MultiRootedPartialArborescence.verts]

/-- Characterization of membership in `T.arbEdges`. -/
theorem MultiRootedPartialArborescence.mem_arbEdges_iff {G : Graph} {roots : Finset ℕ}
    (T : MultiRootedPartialArborescence G roots) {e : Fin G.edges.length} :
    e ∈ T.arbEdges ↔ ∃ r, ∃ hr : r ∈ T.usedRoots, e ∈ (T.comp r hr).edges := by
  simp [MultiRootedPartialArborescence.arbEdges]

/-- Every vertex of `T` is a declared vertex of `G`. -/
theorem MultiRootedPartialArborescence.verts_sub {G : Graph} {roots : Finset ℕ}
    (T : MultiRootedPartialArborescence G roots) {v : ℕ} (hv : v ∈ T.verts) : v ∈ G.vertices := by
  obtain ⟨r, hr, hvr⟩ := T.mem_verts_iff.mp hv
  exact (T.comp r hr).verts_sub v hvr

/-- Every active root belongs to `T.verts`. -/
theorem MultiRootedPartialArborescence.usedRoot_mem_verts {G : Graph} {roots : Finset ℕ}
    (T : MultiRootedPartialArborescence G roots) {r : ℕ} (hr : r ∈ T.usedRoots) : r ∈ T.verts :=
  T.mem_verts_iff.mpr ⟨r, hr, (T.comp r hr).root_mem⟩

/-- Every edge of `T.allEdges` has both endpoints in `T.verts`. -/
theorem MultiRootedPartialArborescence.allEdges_in {G : Graph} {roots : Finset ℕ}
    (T : MultiRootedPartialArborescence G roots) {e : Fin G.edges.length} (he : e ∈ T.allEdges) :
    (G.edges[e]).1 ∈ T.verts ∧ (G.edges[e]).2 ∈ T.verts := by
  rcases Finset.mem_union.mp he with heF | heA
  · exact T.extraEdges_in e heF
  · obtain ⟨r, hr, her⟩ := T.mem_arbEdges_iff.mp heA
    exact ⟨T.mem_verts_iff.mpr ⟨r, hr, ((T.comp r hr).edges_in e her).1⟩,
      T.mem_verts_iff.mpr ⟨r, hr, ((T.comp r hr).edges_in e her).2⟩⟩

/-- Every vertex in `T.verts` is reachable from some active root using only `T.arbEdges`. -/
theorem MultiRootedPartialArborescence.reachable_in_arbEdges {G : Graph} {roots : Finset ℕ}
    (T : MultiRootedPartialArborescence G roots) {v : ℕ} (hv : v ∈ T.verts) :
    ∃ r ∈ T.usedRoots, Reachable G T.arbEdges r v := by
  obtain ⟨r, hr, hvr⟩ := T.mem_verts_iff.mp hv
  have hsub : (T.comp r hr).edges ⊆ T.arbEdges := fun e he => T.mem_arbEdges_iff.mpr ⟨r, hr, he⟩
  exact ⟨r, hr, ((T.comp r hr).reachable v hvr).mono hsub⟩

/-- Cost of `E(T) \ F` equals the sum of the component arborescence costs. -/
theorem MultiRootedPartialArborescence.edgeSetCost_arbEdges {G : Graph} {roots : Finset ℕ}
    (T : MultiRootedPartialArborescence G roots) (c : Fin G.edges.length → ℝ) :
    edgeSetCost c T.arbEdges =
      ∑ x ∈ T.usedRoots.attach, edgeSetCost c (T.comp x.1 x.2).edges := by
  simp only [edgeSetCost_eq_sum]
  unfold MultiRootedPartialArborescence.arbEdges
  refine Finset.sum_biUnion fun x _ y _ hxy => ?_
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro e hex hey
  have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
  exact Finset.disjoint_left.mp (T.pairwise_disjoint x.1 x.2 y.1 y.2 hne)
    ((T.comp x.1 x.2).edges_in e hex).1 ((T.comp y.1 y.2).edges_in e hey).1

/-- Contracting a multi-rooted partial arborescence into any of its vertices preserves planarity. -/
theorem MultiRootedPartialArborescence.isPlanar_contract {G : Graph} {roots : Finset ℕ}
    (hG : ValidGraph G) (hP : IsPlanar G) (T : MultiRootedPartialArborescence G roots)
    {rT : ℕ} (hrT : rT ∈ T.verts) :
    IsPlanar (contractVerticesGraph G T.verts rT) :=
  isPlanar_contractVerticesGraph hG hP hrT (fun _ hv => T.verts_sub hv) T.allEdges
    (fun _ he => T.allEdges_in he) (fun v hv => T.weakly_connected rT hrT v hv)

/-- Trivial singleton multi-rooted partial arborescence consisting of a single root `{r₀}` and no
edges. -/
def MultiRootedPartialArborescence.singleton (G : Graph) (roots : Finset ℕ) (r₀ : ℕ)
    (hr₀ : r₀ ∈ roots) (hr₀V : r₀ ∈ G.vertices) : MultiRootedPartialArborescence G roots where
  usedRoots := {r₀}
  usedRoots_sub := Finset.singleton_subset_iff.mpr hr₀
  usedRoots_nonempty := Finset.singleton_nonempty r₀
  comp r hr :=
    { verts := {r}
      edges := ∅
      verts_sub v hv := by
        rw [Finset.mem_singleton.mp hv, Finset.mem_singleton.mp hr]
        exact hr₀V
      root_mem := Finset.mem_singleton_self r
      edges_in _ he := (Finset.notMem_empty _ he).elim
      root_indeg_zero _ he := (Finset.notMem_empty _ he).elim
      indeg_one v hv hne := (hne (Finset.mem_singleton.mp hv)).elim
      reachable v hv := by
        rw [Finset.mem_singleton.mp hv]
        exact Reachable.refl _ _ _ }
  pairwise_disjoint r₁ h₁ r₂ h₂ hne :=
    (hne ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm)).elim
  extraEdges := ∅
  extraEdges_disjoint _ _ := Finset.disjoint_empty_left _
  extraEdges_in _ he := (Finset.notMem_empty _ he).elim
  weakly_connected u hu v hv := by
    simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists,
      Finset.mem_singleton] at hu hv
    obtain ⟨a, ha, hua⟩ := hu
    obtain ⟨b, hb, hvb⟩ := hv
    have huv : u = v := hua.trans (ha.trans (hb.symm.trans hvb.symm))
    rw [huv]
    exact WeaklyReachable.refl _ _ _
  acyclic x hsupp _ := by
    funext e
    cases h : x e
    · rfl
    · have hm := hsupp e h
      simp only [Finset.empty_union, Finset.mem_biUnion, Finset.mem_attach, true_and,
        Subtype.exists, Finset.mem_singleton] at hm
      obtain ⟨_, _, he'⟩ := hm
      exact (Finset.notMem_empty e he').elim

/-- Vertex set of `MultiRootedPartialArborescence.singleton`. -/
@[simp]
theorem MultiRootedPartialArborescence.singleton_verts (G : Graph) (roots : Finset ℕ) (r₀ : ℕ)
    (hr₀ : r₀ ∈ roots) (hr₀V : r₀ ∈ G.vertices) :
    (MultiRootedPartialArborescence.singleton G roots r₀ hr₀ hr₀V).verts = {r₀} := by
  ext v
  simp [MultiRootedPartialArborescence.verts, MultiRootedPartialArborescence.singleton]

/-- Component of `MultiRootedPartialArborescence.singleton` has empty edge set and `{r₀}` vertices.
-/
theorem MultiRootedPartialArborescence.singleton_comp_eq (G : Graph) (roots : Finset ℕ) (r₀ : ℕ)
    (hr₀ : r₀ ∈ roots) (hr₀V : r₀ ∈ G.vertices) (r : ℕ)
    (hr : r ∈ (MultiRootedPartialArborescence.singleton G roots r₀ hr₀ hr₀V).usedRoots) :
    ((MultiRootedPartialArborescence.singleton G roots r₀ hr₀ hr₀V).comp r hr).verts = {r} ∧
    ((MultiRootedPartialArborescence.singleton G roots r₀ hr₀ hr₀V).comp r hr).edges = ∅ :=
  ⟨rfl, rfl⟩

end Papers.arxiv_2302_04747
