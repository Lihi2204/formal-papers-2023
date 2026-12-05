module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark de Berg, Andrés López Martínez, Frits
   Spieksma, "Finding Diverse Minimum s-t Cuts", arXiv:2303.07290,
   https://arxiv.org/abs/2303.07290. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07290.Submodularity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Section 4 Structural Theory: Path Graphs, Sweeping Algorithm, and Disjoint Min-Cuts

Formalization of the structural definitions, claims, observations, lemmas, and source-error
witnesses of Section 4 of Mark de Berg, Andrés López Martínez, and Frits Spieksma,
*"Finding Diverse Minimum s-t Cuts"* (`arXiv:2303.07290`):

* `STPathGraph` (Definition 4.1, `main.tex:588-591`) and `AugmentedPathGraph` (Definition 4.8,
  `main.tex:1003-1005`), plus `claim_pathGraphSameSet` (Claim 4.9, `main.tex:1009-1011`).
* Crossing and invalid edges `invalidEdges` (`E_inv(X)`), compiling counterexample
  `observation_invalidBasic_counterexample` for the literal statement of Observation 4.2 without
  disjointness (`main.tex:707-709`), and repaired `observation_invalidBasic` under `X < Y` and
  `Disjoint X.edges Y.edges` (`main.tex:667`).
* Compiling counterexample `claim_leftmostGraph_literal_counterexample` for the literal inequality
  `d(C̃) ≤ d(C)` in Claim 4.4 (`main.tex:914-918`), and repaired `claim_leftmostGraph` proving
  `d̂(C̃) ≤ d̂(C)` and `d(C) ≤ d(C̃)` for both leftmost and rightmost replacements.
* Residual-closure sweeping (`disjointSweep`, Algorithm 1, `main.tex:714-750`), proving
  `claim_leftmostCuts` (Claim 4.6), `obs_new` (Observation 4.7), and `lemma_algorithmCorrectness`
  (Lemma 4.5, Properties (i)–(iv)).

## Main definitions

* `Papers.arxiv_2303_07290.pathArcSet`, `STPathGraph`, `AugmentedPathGraph`,
  `augmentedPathGraph`, `invalidEdges`, `resRel`, `resClosure`, `disjointSweep`.

## Main results

* `Papers.arxiv_2303_07290.observation_invalidBasic_counterexample`,
  `Papers.arxiv_2303_07290.observation_invalidBasic`: Observation 4.2 (counterexample + repair).
* `Papers.arxiv_2303_07290.claim_leftmostGraph_literal_counterexample`,
  `Papers.arxiv_2303_07290.claim_leftmostGraph`: Claim 4.4 (counterexample + repair).
* `Papers.arxiv_2303_07290.claim_leftmostCuts`: Claim 4.6 (`main.tex:973-975`).
* `Papers.arxiv_2303_07290.obs_new`: Observation 4.7 (`main.tex:981-983`).
* `Papers.arxiv_2303_07290.lemma_algorithmCorrectness`: Lemma 4.5 (`main.tex:940-942`).
* `Papers.arxiv_2303_07290.claim_pathGraphSameSet`: Claim 4.9 (`main.tex:1009-1011`).
-/

public section

namespace Papers.arxiv_2303_07290

open Cslib.Algorithms.Lean.MaxFlow

section DisjointMinCuts

section PathArcVertSets

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Path Graphs (Definition 4.1) and Augmented Path Graphs (Definition 4.8) -/

private theorem getElem_zip_tail {α : Type*} {l : List α} {k : ℕ}
    (hk : k < (l.zip l.tail).length) :
    (l.zip l.tail)[k] =
      (l[k]'(by rw [List.length_zip, List.length_tail] at hk; omega),
       l[k + 1]'(by rw [List.length_zip, List.length_tail] at hk; omega)) := by
  simp [List.getElem_zip, List.getElem_tail]

/-- The finite set of all path edges appearing along a family `P : Fin lam → List V` of paths. -/
def pathArcSet {lam : ℕ} (P : Fin lam → List V) : Finset (V × V) :=
  Finset.univ.biUnion fun i => ((P i).zip (P i).tail).toFinset

omit [Fintype V] in
/-- Membership characterization for `pathArcSet`. -/
theorem mem_pathArcSet {lam : ℕ} {P : Fin lam → List V} {e : V × V} :
    e ∈ pathArcSet P ↔ ∃ i : Fin lam, e ∈ (P i).zip (P i).tail := by
  simp [pathArcSet]

/-- The set of vertices covered by a path family `P`. -/
def pathVertSet {lam : ℕ} (P : Fin lam → List V) : Finset V :=
  Finset.univ.biUnion fun i => (P i).toFinset

omit [Fintype V] in
theorem mem_pathVertSet {lam : ℕ} {P : Fin lam → List V} {v : V} :
    v ∈ pathVertSet P ↔ ∃ i : Fin lam, v ∈ P i := by
  simp [pathVertSet]

end PathArcVertSets

/-- **Definition 4.1 (`s`–`t` path graph)** (`main.tex:588-591`): a digraph `G` with terminals
`s ≠ t` and a maximum-cardinality family `P` of `minCutSize G s t` pairwise arc-disjoint simple
`s`–`t` dipaths covering all vertices of `G`. -/
structure STPathGraph (V : Type*) [Fintype V] [DecidableEq V] where
  /-- Underlying directed graph `H_{s,t}`. -/
  graph : Digraph V
  /-- Decidable adjacency on `graph`. -/
  decAdj : DecidableRel graph.Adj
  /-- Source terminal `s`. -/
  s : V
  /-- Sink terminal `t`. -/
  t : V
  /-- Terminals are distinct. -/
  hst : s ≠ t
  /-- Maximum arc-disjoint `s`–`t` dipath decomposition `P`. -/
  paths : Fin (@minCutSize V _ graph decAdj s t) → List V
  /-- Each `paths i` is a simple directed `s`–`t` path in `graph`. -/
  isDipath : ∀ i, graph.IsDipath s t (paths i)
  /-- The paths are pairwise arc-disjoint. -/
  arcDisjoint : Digraph.ArcDisjoint paths
  /-- Every vertex of `V` is covered by at least one path in `paths`. -/
  covers : ∀ v : V, ∃ i, v ∈ paths i

/-- **Definition 4.8 (Augmented `s`–`t` path graph)** (`main.tex:1003-1005`): keeps path edges
`pathArcs` and non-path edges `nonPathArcs` distinct (as a two-layer multigraph on `verts`), so
bypasses over a path edge `(u, v)` through vertices outside `verts` are faithfully preserved. -/
structure AugmentedPathGraph (V : Type*) [DecidableEq V] where
  /-- Vertex subset `V(H_{s,t}(G)) = V(P)`. -/
  verts : Finset V
  /-- Source terminal `s ∈ verts`. -/
  s : V
  /-- Sink terminal `t ∈ verts`. -/
  t : V
  /-- Height `λ = |P|`. -/
  height : ℕ
  /-- Edge-disjoint `s`–`t` paths `P`. -/
  paths : Fin height → List V
  /-- Non-path edges (including bypasses through `V(G) \ verts`). -/
  nonPathArcs : Finset (V × V)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Non-path edges of an `s`–`t` path graph (`E(H_{s,t}) \ E(P)`). -/
noncomputable def STPathGraph.nonPathArcs (H : STPathGraph V) : Finset (V × V) :=
  let _ := H.decAdj
  arcSet H.graph \ pathArcSet H.paths

/-- A valid `s`–`t` cut in an `AugmentedPathGraph` is a subset `X ⊆ pathArcSet H.paths` of size
`H.height` that hits every `s`–`t` walk in the two-layer multigraph `(pathArcSet H.paths,
H.nonPathArcs)`. -/
def AugmentedPathGraph.IsMinCut (H : AugmentedPathGraph V) (X : Finset (V × V)) : Prop :=
  X ⊆ pathArcSet H.paths ∧ X.card = H.height ∧
    ¬ Relation.ReflTransGen
        (fun a b => ((a, b) ∈ pathArcSet H.paths ∧ (a, b) ∉ X) ∨ (a, b) ∈ H.nonPathArcs)
        H.s H.t

omit [Fintype V] in
/-- Semantic characterization of `AugmentedPathGraph.IsMinCut`. -/
theorem AugmentedPathGraph.isMinCut_iff (H : AugmentedPathGraph V) (X : Finset (V × V)) :
    H.IsMinCut X ↔
      X ⊆ pathArcSet H.paths ∧ X.card = H.height ∧
        ¬ Relation.ReflTransGen
            (fun a b => ((a, b) ∈ pathArcSet H.paths ∧ (a, b) ∉ X) ∨ (a, b) ∈ H.nonPathArcs)
            H.s H.t :=
  Iff.rfl

/-- Construct the augmented `s`–`t` path graph `H_{s,t}(G)` from a digraph `G` and any maximum
arc-disjoint family `P : Fin (minCutSize G s t) → List V` (Definition 4.8, `main.tex:1003-1005`).
Non-path arcs `(u, v)` connect `u, v ∈ V(P)` whenever `v` is reachable from `u` in `G` by a
non-trivial path using no edge of `P` whose internal vertices lie outside `V(P)`. -/
noncomputable def augmentedPathGraph (G : Digraph V) [DecidableRel G.Adj] {s t : V}
    (P : Fin (minCutSize G s t) → List V) : AugmentedPathGraph V := by
  classical
  let VH := pathVertSet P
  let EP := pathArcSet P
  exact
    { verts := VH
      s := s
      t := t
      height := minCutSize G s t
      paths := P
      nonPathArcs := Finset.univ.filter fun e : V × V =>
        e.1 ∈ VH ∧ e.2 ∈ VH ∧
          ((G.Adj e.1 e.2 ∧ e ∉ EP) ∨
            ∃ z w : V, z ∉ VH ∧ w ∉ VH ∧ G.Adj e.1 z ∧
              Relation.ReflTransGen (fun a b => a ∉ VH ∧ b ∉ VH ∧ G.Adj a b) z w ∧
              G.Adj w e.2) }

theorem mem_augmentedPathGraph_nonPathArcs (G : Digraph V) [DecidableRel G.Adj] {s t : V}
    (P : Fin (minCutSize G s t) → List V) (e : V × V) :
    e ∈ (augmentedPathGraph G P).nonPathArcs ↔
      e.1 ∈ pathVertSet P ∧ e.2 ∈ pathVertSet P ∧
        ((G.Adj e.1 e.2 ∧ e ∉ pathArcSet P) ∨
          ∃ z w : V, z ∉ pathVertSet P ∧ w ∉ pathVertSet P ∧ G.Adj e.1 z ∧
            Relation.ReflTransGen
              (fun a b => a ∉ pathVertSet P ∧ b ∉ pathVertSet P ∧ G.Adj a b) z w ∧
            G.Adj w e.2) := by
  classical
  simp [augmentedPathGraph]

theorem augmentedPathGraph_s (G : Digraph V) [DecidableRel G.Adj] {s t : V}
    (P : Fin (minCutSize G s t) → List V) : (augmentedPathGraph G P).s = s := by rfl

theorem augmentedPathGraph_t (G : Digraph V) [DecidableRel G.Adj] {s t : V}
    (P : Fin (minCutSize G s t) → List V) : (augmentedPathGraph G P).t = t := by rfl

theorem augmentedPathGraph_height (G : Digraph V) [DecidableRel G.Adj] {s t : V}
    (P : Fin (minCutSize G s t) → List V) :
    (augmentedPathGraph G P).height = minCutSize G s t := by rfl

theorem augmentedPathGraph_pathArcSet (G : Digraph V) [DecidableRel G.Adj] {s t : V}
    (P : Fin (minCutSize G s t) → List V) :
    pathArcSet (augmentedPathGraph G P).paths = pathArcSet P := by rfl

/-- **Claim 4.9** (Section 4.2, `main.tex:1009-1011`): for any digraph `G`, `s ≠ t`, and maximum
arc-disjoint path family `P`, the augmented `s`–`t` path graph `H_{s,t}(G)` has the exact same set
of minimum `s`–`t` cuts as `G`. -/
theorem claim_pathGraphSameSet (G : Digraph V) [DecidableRel G.Adj] {s t : V}
    {P : Fin (minCutSize G s t) → List V}
    (hP : ∀ i, G.IsDipath s t (P i)) (hdisj : Digraph.ArcDisjoint P)
    (X : Finset (V × V)) :
    IsMinSTCut G s t X ↔ (augmentedPathGraph G P).IsMinCut X := by
  classical
  let H := augmentedPathGraph G P
  have hEP_sub : pathArcSet P ⊆ arcSet G := by
    intro e he
    rw [mem_pathArcSet] at he
    obtain ⟨i, hi⟩ := he
    rw [mem_arcSet]
    exact (Digraph.isChain_iff_forall_mem_zip_tail.mp (hP i).2.2.2) e hi
  have hnonPath_reach : ∀ {a b : V}, (a, b) ∈ H.nonPathArcs →
      Relation.ReflTransGen (fun u v => G.Adj u v ∧ (u, v) ∉ pathArcSet P) a b := by
    intro a b hab
    simp only [H, augmentedPathGraph, Finset.mem_filter, Finset.mem_univ, true_and] at hab
    rcases hab.2.2 with ⟨hadj, hnotEP⟩ | ⟨z, w, hz, hw, haz, hzw, hwt⟩
    · exact Relation.ReflTransGen.single ⟨hadj, hnotEP⟩
    · have haz_not : (a, z) ∉ pathArcSet P := by
        intro hmem; rw [mem_pathArcSet] at hmem; obtain ⟨i, hi⟩ := hmem
        exact hz (mem_pathVertSet.mpr ⟨i, by
          obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hi
          have h1 := congrArg Prod.snd hget
          rw [getElem_zip_tail hk] at h1
          dsimp only at h1
          have hkl : k + 1 < (P i).length := by rw [List.length_zip, List.length_tail] at hk; omega
          exact h1 ▸ List.getElem_mem hkl⟩)
      have hwt_not : (w, b) ∉ pathArcSet P := by
        intro hmem; rw [mem_pathArcSet] at hmem; obtain ⟨i, hi⟩ := hmem
        exact hw (mem_pathVertSet.mpr ⟨i, by
          obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hi
          have h1 := congrArg Prod.fst hget
          rw [getElem_zip_tail hk] at h1
          dsimp only at h1
          have hkl : k < (P i).length := by rw [List.length_zip, List.length_tail] at hk; omega
          exact h1 ▸ List.getElem_mem hkl⟩)
      have hzw_gen : ∀ w',
          Relation.ReflTransGen
            (fun a c => a ∉ pathVertSet P ∧ c ∉ pathVertSet P ∧ G.Adj a c) z w' →
          Relation.ReflTransGen (fun u v => G.Adj u v ∧ (u, v) ∉ pathArcSet P) z w' := by
        intro w' h
        induction h with
        | refl => exact Relation.ReflTransGen.refl
        | @tail u v _ huv ih =>
          refine ih.tail ⟨huv.2.2, fun hmem => ?_⟩
          rw [mem_pathArcSet] at hmem; obtain ⟨i, hi⟩ := hmem
          exact huv.1 (mem_pathVertSet.mpr ⟨i, by
            obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hi
            have h1 := congrArg Prod.fst hget
            rw [getElem_zip_tail hk] at h1
            dsimp only at h1
            have hkl : k < (P i).length := by rw [List.length_zip, List.length_tail] at hk; omega
            exact h1 ▸ List.getElem_mem hkl⟩)
      exact (Relation.ReflTransGen.single ⟨haz, haz_not⟩).trans
        ((hzw_gen w hzw).trans (Relation.ReflTransGen.single ⟨hwt, hwt_not⟩))
  constructor
  · intro hX
    have hsub : X ⊆ pathArcSet P := fun e he => by
      obtain ⟨i, hi⟩ := (minCut_arc_partition hP hdisj hX).2 e he
      exact mem_pathArcSet.mpr ⟨i, hi⟩
    refine ⟨hsub, hX.card_eq_minCutSize, fun hreach => ?_⟩
    have hG_reach : ∀ b,
        Relation.ReflTransGen
          (fun a c => ((a, c) ∈ pathArcSet P ∧ (a, c) ∉ X) ∨ (a, c) ∈ H.nonPathArcs) s b →
        Relation.ReflTransGen (fun a c => G.Adj a c ∧ (a, c) ∉ X) s b := by
      intro b hb
      induction hb with
      | refl => exact Relation.ReflTransGen.refl
      | @tail u v _ huv ih =>
        rcases huv with ⟨hEP, hnotX⟩ | hnp
        · exact ih.tail ⟨mem_arcSet.mp (hEP_sub hEP), hnotX⟩
        · have hnp' := hnonPath_reach hnp
          have hlift : ∀ x,
              Relation.ReflTransGen (fun a c => G.Adj a c ∧ (a, c) ∉ pathArcSet P) u x →
              Relation.ReflTransGen (fun a c => G.Adj a c ∧ (a, c) ∉ X) u x := by
            intro x hx
            induction hx with
            | refl => exact Relation.ReflTransGen.refl
            | @tail p q _ hpq ih2 => exact ih2.tail ⟨hpq.1, fun hmem => hpq.2 (hsub hmem)⟩
          exact ih.trans (hlift v hnp')
    exact not_mem_reachSet_of_isSTCut hX.isSTCut (mem_reachSet.mpr (hG_reach t hreach))
  · rintro ⟨hsub, hcard, hno⟩
    have hX_sub_G : X ⊆ arcSet G := hsub.trans hEP_sub
    have hno_G : ∀ p : List V, G.IsDipath s t p → ∃ e ∈ p.zip p.tail, e ∈ X := by
      intro p hp
      by_contra hnone
      push Not at hnone
      apply hno
      have hp_len : 0 < p.length := by
        cases p with | nil => exact absurd hp.2.1 (by simp) | cons _ _ => simp
      have hhead : p[0]'hp_len = s := by
        have := hp.2.1; rw [List.head?_eq_some_iff] at this; obtain ⟨tl, htl⟩ := this; simp [htl]
      have hlast : p[p.length - 1]'(by omega) = t := by
        have := hp.2.2.1; rw [List.getLast?_eq_some_iff] at this
        obtain ⟨init, hinit⟩ := this; simp [hinit]
      have hadj : ∀ k (hk : k + 1 < p.length), G.Adj (p[k]'(by omega)) (p[k + 1]'hk) ∧
          (p[k]'(by omega), p[k + 1]'hk) ∉ X := by
        intro k hk
        have hkl : k < (p.zip p.tail).length := by rw [List.length_zip, List.length_tail]; omega
        have hmem := List.getElem_mem hkl
        have ha := (Digraph.isChain_iff_forall_mem_zip_tail.mp hp.2.2.2) _ hmem
        have hn := hnone _ hmem
        rw [getElem_zip_tail hkl] at ha hn
        exact ⟨ha, hn⟩
      -- If `minCutSize G s t = 0`, then `s` cannot reach `t` in `G` at all.
      by_cases hlam0 : minCutSize G s t = 0
      · have hX0 : X = ∅ := Finset.card_eq_zero.mp (hcard.trans hlam0)
        have hst : s ≠ t := by
          intro heq; subst heq; exact hno Relation.ReflTransGen.refl
        obtain ⟨X₀, hX₀⟩ := exists_isMinSTCut G hst
        have hX₀0 : X₀ = ∅ := Finset.card_eq_zero.mp (hX₀.card_eq_minCutSize.trans hlam0)
        obtain ⟨e, _, he0⟩ := hX₀.isSTCut.isArcCut p hp
        rw [hX₀0] at he0; simp at he0
      · have hlam_pos : 0 < minCutSize G s t := Nat.pos_of_ne_zero hlam0
        let i0 : Fin (minCutSize G s t) := ⟨0, hlam_pos⟩
        have hs_VH : s ∈ pathVertSet P := mem_pathVertSet.mpr ⟨i0, by
          have := (hP i0).2.1; rw [List.head?_eq_some_iff] at this
          obtain ⟨tl, htl⟩ := this; rw [htl]; simp⟩
        have ht_VH : t ∈ pathVertSet P := mem_pathVertSet.mpr ⟨i0, by
          have := (hP i0).2.2.1; rw [List.getLast?_eq_some_iff] at this
          obtain ⟨init, hinit⟩ := this; rw [hinit]; simp⟩
        -- Strong induction on `p.length - 1 - k`: every `p[k] ∈ VH` reaches `t` in `H \ X`.
        let R := fun a b => ((a, b) ∈ pathArcSet P ∧ (a, b) ∉ X) ∨ (a, b) ∈ H.nonPathArcs
        have hreach_from : ∀ d, ∀ k (hk : k < p.length), p.length - 1 - k = d →
            p[k]'hk ∈ pathVertSet P → Relation.ReflTransGen R (p[k]'hk) t := by
          intro d
          induction d using Nat.strong_induction_on with
          | ind d ih =>
            intro k hk hd hkVH
            by_cases hk_last : k = p.length - 1
            · subst hk_last; rw [hlast]
            · have hk1 : k + 1 < p.length := by omega
              by_cases hk1_VH : p[k + 1]'hk1 ∈ pathVertSet P
              · have hstep : R (p[k]'hk) (p[k + 1]'hk1) := by
                  obtain ⟨ha, hnx⟩ := hadj k hk1
                  by_cases hEP : (p[k]'hk, p[k + 1]'hk1) ∈ pathArcSet P
                  · exact Or.inl ⟨hEP, hnx⟩
                  · exact Or.inr (by
                      simp only [H, augmentedPathGraph, Finset.mem_filter, Finset.mem_univ,
                        true_and]
                      exact ⟨hkVH, hk1_VH, Or.inl ⟨ha, hEP⟩⟩)
                exact Relation.ReflTransGen.head hstep
                  (ih (p.length - 1 - (k + 1)) (by omega) (k + 1) hk1 rfl hk1_VH)
              · -- Find the next index `m > k + 1` where `p[m] ∈ pathVertSet P`.
                have hk1_ne_last : k + 1 ≠ p.length - 1 := by
                  intro h
                  have hpeq : p[k + 1]'hk1 = t := by
                    have := hlast
                    simpa only [h] using this
                  exact hk1_VH (hpeq.symm ▸ ht_VH)
                have hex_m : ∃ m, k + 1 < m ∧ ∃ hm : m < p.length, p[m]'hm ∈ pathVertSet P :=
                  ⟨p.length - 1, by omega, by omega, by rw [hlast]; exact ht_VH⟩
                let m := Nat.find hex_m
                obtain ⟨hm_gt, hm_lt, hm_VH⟩ := Nat.find_spec hex_m
                have hmid_out : ∀ r (hr : r < p.length), k + 1 ≤ r → r < m →
                    p[r]'hr ∉ pathVertSet P := fun r hr hr1 hr2 hmem => by
                  by_cases hreq : r = k + 1
                  · exact hk1_VH (hreq ▸ hmem)
                  · exact Nat.find_min hex_m hr2 ⟨by omega, hr, hmem⟩
                have hwalk_mid : ∀ diff, ∀ r (hr : r < p.length),
                    r = (k + 1) + diff → r ≤ m - 1 →
                    Relation.ReflTransGen
                      (fun a b => a ∉ pathVertSet P ∧ b ∉ pathVertSet P ∧ G.Adj a b)
                      (p[k + 1]'hk1) (p[r]'hr) := by
                  intro diff
                  induction diff with
                  | zero =>
                    intro r hr hr_eq _
                    have : r = k + 1 := by omega
                    subst this; exact Relation.ReflTransGen.refl
                  | succ diff ihd =>
                    intro r hr hr_eq hr_le
                    have hr' : r - 1 < p.length := by omega
                    have hprev := ihd (r - 1) hr' (by omega) (by omega)
                    have h1 : p[r - 1]'hr' ∉ pathVertSet P :=
                      hmid_out (r - 1) hr' (by omega) (by omega)
                    have h2 : p[r]'hr ∉ pathVertSet P := hmid_out r hr (by omega) (by omega)
                    have h3 := (hadj (r - 1) (by omega)).1
                    have heq : r - 1 + 1 = r := by omega
                    exact hprev.tail ⟨h1, h2, by simpa only [heq] using h3⟩
                have hnp : (p[k]'hk, p[m]'hm_lt) ∈ H.nonPathArcs := by
                  simp only [H, augmentedPathGraph, Finset.mem_filter, Finset.mem_univ, true_and]
                  refine ⟨hkVH, hm_VH, Or.inr ⟨p[k + 1]'hk1, p[m - 1]'(by omega),
                    hk1_VH, hmid_out (m - 1) (by omega) (by omega) (by omega), (hadj k hk1).1,
                    hwalk_mid (m - 1 - (k + 1)) (m - 1) (by omega) (by omega) le_rfl, ?_⟩⟩
                  have h3 := (hadj (m - 1) (by omega)).1
                  have heq : m - 1 + 1 = m := by omega
                  simpa only [heq] using h3
                exact Relation.ReflTransGen.head (Or.inr hnp)
                  (ih (p.length - 1 - m) (by omega) m hm_lt rfl hm_VH)
        have h0 := hreach_from (p.length - 1 - 0) 0 hp_len rfl (hhead.symm ▸ hs_VH)
        rwa [hhead] at h0
    have hX_cut : IsSTCut G s t X := isSTCut_iff.mpr ⟨hX_sub_G, hno_G⟩
    exact isMinSTCut_iff.mpr ⟨hX_cut, fun Y hY => hcard.symm ▸ minCutSize_le_card hY⟩

/-! ### Crossing / Invalid Edges and Observation 4.2 (Counterexample + Repair) -/

/-- Path-order relation `u ≤_p v` along a simple path `p`: vertex `u` appears at or before `v` in
`p`. -/
def PathVertLE (p : List V) (u v : V) : Prop :=
  ∃ (a b : ℕ) (ha : a < p.length) (hb : b < p.length), a ≤ b ∧ p[a]'ha = u ∧ p[b]'hb = v

/-- Strict path-order relation `f ≺_p g` between two arcs of a simple path `p`. -/
def PathArcLT (p : List V) (f g : V × V) : Prop :=
  ∃ (a b : ℕ) (ha : a < (p.zip p.tail).length) (hb : b < (p.zip p.tail).length),
    a < b ∧ (p.zip p.tail)[a]'ha = f ∧ (p.zip p.tail)[b]'hb = g

/-- **Invalid edges `E_inv(X)`** (Section 4.1, `main.tex:667`): a path edge `g = (w, w')` on
`p₁ = P i₁` is invalid with respect to `X` if there exist `e = (u, u') ∈ X` and `f = (v, v') ∈ X`
with `f ≺_{p₁} g` and a non-path edge `h = (u', z) ∈ E(G) \ E(P)` such that `w' ≤_{p₁} z`. -/
def IsInvalidEdge (G : Digraph V) {lam : ℕ} (P : Fin lam → List V)
    (X : Finset (V × V)) (g : V × V) : Prop :=
  ∃ (i₁ : Fin lam) (e f : V × V) (z : V),
    e ∈ X ∧ f ∈ X ∧ PathArcLT (P i₁) f g ∧
    G.Adj e.2 z ∧ (e.2, z) ∉ pathArcSet P ∧ PathVertLE (P i₁) g.2 z

private def obs42CounterG : Digraph (Fin 5) where
  Adj a b :=
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 4) ∨
    (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 4) ∨
    (a = 1 ∧ b = 3)

private instance instDecObs42CounterG : DecidableRel obs42CounterG.Adj := fun a b => by
  unfold obs42CounterG; dsimp only; infer_instance

/-- **Counterexample to literal Observation 4.2** (`main.tex:707-709`): omitting the standing
disjointness assumption `Disjoint X Y` (stated at `main.tex:667`) makes `Y > X → Y ∩ E_inv(X) = ∅`
false. On a 5-vertex path graph (`Fin 5`, `s = 0`, `t = 4`) with paths `P₀ = [0, 1, 4]` and
`P₁ = [0, 2, 3, 4]` plus non-path edge `(1, 3)`, `X = {(0, 1), (0, 2)}` and `Y = {(0, 1), (2, 3)}`
are minimum cuts with `X < Y` (sharing `(0, 1)`), while `(2, 3) ∈ Y` is invalid w.r.t. `X` via
`e = (0, 1)`, `f = (0, 2)`, and crossing edge `h = (1, 3)` (`3 ≤_{P₁} 3`). -/
theorem observation_invalidBasic_counterexample :
    ∃ (G : Digraph (Fin 5)) (_ : DecidableRel G.Adj)
      (P : Fin (@minCutSize (Fin 5) _ G _ 0 4) → List (Fin 5))
      (X Y : MinCut G 0 4) (g : Fin 5 × Fin 5),
      (∀ i, G.IsDipath 0 4 (P i)) ∧ Digraph.ArcDisjoint P ∧ (∀ v : Fin 5, ∃ i, v ∈ P i) ∧
      X < Y ∧ IsInvalidEdge G P X.edges g ∧ g ∈ Y.edges := by
  let p0 : List (Fin 5) := [0, 1, 4]
  let p1 : List (Fin 5) := [0, 2, 3, 4]
  have hp0 : obs42CounterG.IsDipath 0 4 p0 := by
    refine ⟨by decide, rfl, rfl, ?_⟩
    rw [Digraph.isChain_iff_forall_mem_zip_tail]; decide
  have hp1 : obs42CounterG.IsDipath 0 4 p1 := by
    refine ⟨by decide, rfl, rfl, ?_⟩
    rw [Digraph.isChain_iff_forall_mem_zip_tail]; decide
  let P2 : Fin 2 → List (Fin 5) := ![p0, p1]
  have hP2 : ∀ i, obs42CounterG.IsDipath 0 4 (P2 i) := fun i => by fin_cases i <;> assumption
  have hdisj2 : Digraph.ArcDisjoint P2 := by
    intro i j hij e he1 he2
    fin_cases i <;> fin_cases j <;> revert e he1 he2
    · exact fun _ _ _ => absurd rfl hij
    · decide
    · decide
    · exact fun _ _ _ => absurd rfl hij
  have hS0 : obs42CounterG.outArcs {0} = {(0, 1), (0, 2)} := by decide
  have hS1 : obs42CounterG.outArcs {0, 2} = {(0, 1), (2, 3)} := by decide
  have hX_cut : IsSTCut obs42CounterG 0 4 {(0, 1), (0, 2)} := by
    rw [← hS0]; exact isSTCut_outArcs obs42CounterG (by decide) (by decide)
  have hY_cut : IsSTCut obs42CounterG 0 4 {(0, 1), (2, 3)} := by
    rw [← hS1]; exact isSTCut_outArcs obs42CounterG (by decide) (by decide)
  have hlam : minCutSize obs42CounterG 0 4 = 2 := by
    apply le_antisymm
    · exact (minCutSize_le_card hX_cut).trans (by decide)
    · obtain ⟨Z, hZ⟩ := exists_isMinSTCut obs42CounterG (by decide : (0 : Fin 5) ≠ 4)
      rw [← hZ.card_eq_minCutSize]
      exact Digraph.card_le_card_of_arcDisjoint_of_isArcCut hP2 hdisj2 hZ.isSTCut.isArcCut
  have hX_min : IsMinSTCut obs42CounterG 0 4 {(0, 1), (0, 2)} :=
    isMinSTCut_iff.mpr ⟨hX_cut, fun Z hZ => by
      have hc : ({((0 : Fin 5), (1 : Fin 5)), (0, 2)} : Finset (Fin 5 × Fin 5)).card = 2 := by
        decide
      rw [hc, ← hlam]; exact minCutSize_le_card hZ⟩
  have hY_min : IsMinSTCut obs42CounterG 0 4 {(0, 1), (2, 3)} :=
    isMinSTCut_iff.mpr ⟨hY_cut, fun Z hZ => by
      have hc : ({((0 : Fin 5), (1 : Fin 5)), (2, 3)} : Finset (Fin 5 × Fin 5)).card = 2 := by
        decide
      rw [hc, ← hlam]; exact minCutSize_le_card hZ⟩
  let P : Fin (minCutSize obs42CounterG 0 4) → List (Fin 5) := fun i => P2 (Fin.cast hlam i)
  have hP : ∀ i, obs42CounterG.IsDipath 0 4 (P i) := fun i => hP2 _
  have hdisj : Digraph.ArcDisjoint P := fun i j hij => hdisj2 ((Fin.cast_injective _).ne hij)
  let X : MinCut obs42CounterG 0 4 := ⟨{(0, 1), (0, 2)}, hX_min⟩
  let Y : MinCut obs42CounterG 0 4 := ⟨{(0, 1), (2, 3)}, hY_min⟩
  have hcov : ∀ v : Fin 5, ∃ i, v ∈ P i := by
    intro v
    fin_cases v
    · exact ⟨Fin.cast hlam.symm 0, by simp [P, P2, p0]⟩
    · exact ⟨Fin.cast hlam.symm 0, by simp [P, P2, p0]⟩
    · exact ⟨Fin.cast hlam.symm 1, by simp [P, P2, p1]⟩
    · exact ⟨Fin.cast hlam.symm 1, by simp [P, P2, p1]⟩
    · exact ⟨Fin.cast hlam.symm 0, by simp [P, P2, p0]⟩
  have hXY_le : X ≤ Y := by
    rw [minCut_le_iff_reachSet_subset]
    have hSX : reachSet obs42CounterG X.edges 0 = {0} := by
      apply Finset.Subset.antisymm
      · change reachSet obs42CounterG {(0, 1), (0, 2)} 0 ⊆ {0}
        rw [← hS0]; exact reachSet_outArcs_subset obs42CounterG (by decide)
      · intro v hv
        simp only [Finset.mem_singleton] at hv
        subst hv; exact self_mem_reachSet obs42CounterG X.edges 0
    rw [hSX]
    intro v hv
    simp only [Finset.mem_singleton] at hv
    subst hv; exact self_mem_reachSet obs42CounterG Y.edges 0
  have hXY_ne : X ≠ Y := by
    intro h; have := congrArg MinCut.edges h
    have hmem : ((0 : Fin 5), (2 : Fin 5)) ∈ Y.edges :=
      this ▸ (by change ((0 : Fin 5), (2 : Fin 5)) ∈ ({(0, 1), (0, 2)} : Finset _); decide)
    exact absurd hmem (by change ((0 : Fin 5), (2 : Fin 5)) ∉ ({(0, 1), (2, 3)} : Finset _); decide)
  have hinv : IsInvalidEdge obs42CounterG P X.edges (2, 3) := by
    refine ⟨Fin.cast hlam.symm 1, (0, 1), (0, 2), 3,
      by change ((0 : Fin 5), (1 : Fin 5)) ∈ ({(0, 1), (0, 2)} : Finset _); decide,
      by change ((0 : Fin 5), (2 : Fin 5)) ∈ ({(0, 1), (0, 2)} : Finset _); decide,
      ?_, ?_, ?_, ?_⟩
    · have hPi : P (Fin.cast hlam.symm 1) = p1 := by simp [P, P2]
      rw [hPi]
      exact ⟨0, 1, by decide, by decide, by decide, rfl, rfl⟩
    · decide
    · intro hmem
      rw [mem_pathArcSet] at hmem
      obtain ⟨i, hi⟩ := hmem
      have hi' : ((1 : Fin 5), (3 : Fin 5)) ∈
          (P2 (Fin.cast hlam i)).zip (P2 (Fin.cast hlam i)).tail := hi
      generalize Fin.cast hlam i = j at hi'
      fin_cases j <;> simp [P2, p0, p1] at hi'
    · have hPi : P (Fin.cast hlam.symm 1) = p1 := by simp [P, P2]
      rw [hPi]
      exact ⟨2, 2, by decide, by decide, le_rfl, rfl, rfl⟩
  exact ⟨obs42CounterG, instDecObs42CounterG, P, X, Y, (2, 3), hP, hdisj, hcov,
    lt_of_le_of_ne hXY_le hXY_ne, hinv,
    by change ((2 : Fin 5), (3 : Fin 5)) ∈ ({(0, 1), (2, 3)} : Finset _); decide⟩

/-- **Observation 4.2 (repaired)** (`main.tex:667, 707-709`): if `X < Y` AND `Disjoint X.edges
Y.edges` (the standing disjointness assumption of `main.tex:667`), then `Y` contains no edge from
`E_inv(X)`. -/
theorem observation_invalidBasic {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    {P : Fin (minCutSize G s t) → List V}
    (hP : ∀ i, G.IsDipath s t (P i)) (hdisj : Digraph.ArcDisjoint P)
    {X Y : MinCut G s t} (hlt : X < Y) (hXY_disj : Disjoint X.edges Y.edges)
    {g : V × V} (hg_inv : IsInvalidEdge G P X.edges g) :
    g ∉ Y.edges := by
  intro hgY
  obtain ⟨i₁, e, f, z, heX, hfX, ⟨af, ag, haf, hag, hlt_fg, hget_f, hget_g⟩,
    hcross, hcross_np, ⟨aw, az, haw, haz, hle_wz, hget_w, hget_z⟩⟩ := hg_inv
  obtain ⟨i₂, hi₂⟩ := (minCut_arc_partition hP hdisj X.isMin).2 e heX
  obtain ⟨re, hre, hget_e⟩ := List.getElem_of_mem hi₂
  obtain ⟨hrx2, hpx2, hex2⟩ := cutPathIdx_spec hP hdisj X i₂
  obtain ⟨hry2, hpy2, hey2⟩ := cutPathIdx_spec hP hdisj Y i₂
  obtain ⟨hrx1, hpx1, hex1⟩ := cutPathIdx_spec hP hdisj X i₁
  obtain ⟨hry1, hpy1, hey1⟩ := cutPathIdx_spec hP hdisj Y i₁
  have hrx2_eq : re = cutPathIdx hP hdisj X i₂ := (hex2 re hre).mp (hget_e.symm ▸ heX)
  have hle_i2 : cutPathIdx hP hdisj X i₂ ≤ cutPathIdx hP hdisj Y i₂ :=
    ((minCut_le_iff_forall_cutPathIdx_le hP hdisj).mp hlt.le) i₂
  have hne_i2 : cutPathIdx hP hdisj X i₂ ≠ cutPathIdx hP hdisj Y i₂ := by
    intro heq
    have hmemY : e ∈ Y.edges := by
      rw [← hget_e, hey2 re hre, ← heq, ← hrx2_eq]
    exact Finset.disjoint_left.mp hXY_disj heX hmemY
  have hlt_i2 : re + 1 ≤ cutPathIdx hP hdisj Y i₂ := by omega
  have hre1_lt : re + 1 < (P i₂).length := by rw [List.length_zip, List.length_tail] at hre; omega
  have he2_eq : (P i₂)[re + 1]'hre1_lt = e.2 := by
    have := congrArg Prod.snd hget_e; rwa [getElem_zip_tail hre] at this
  have he2_in_Y : e.2 ∈ reachSet G Y.edges s := by
    rw [← he2_eq, hpy2 (re + 1) hre1_lt]; exact hlt_i2
  have hcross_notY : (e.2, z) ∉ Y.edges := fun hmem =>
    hcross_np (mem_pathArcSet.mpr ((minCut_arc_partition hP hdisj Y.isMin).2 _ hmem))
  have hz_in_Y : z ∈ reachSet G Y.edges s :=
    mem_reachSet.mpr ((mem_reachSet.mp he2_in_Y).tail ⟨hcross, hcross_notY⟩)
  have hz_le : az ≤ cutPathIdx hP hdisj Y i₁ := (hpy1 az haz).mp (hget_z.symm ▸ hz_in_Y)
  have hag_eq : ag = cutPathIdx hP hdisj Y i₁ := (hey1 ag hag).mp (hget_g.symm ▸ hgY)
  have hag1_lt : ag + 1 < (P i₁).length := by rw [List.length_zip, List.length_tail] at hag; omega
  have hg2_eq : (P i₁)[ag + 1]'hag1_lt = g.2 := by
    have := congrArg Prod.snd hget_g; rwa [getElem_zip_tail hag] at this
  have haw_eq : aw = ag + 1 := (List.Nodup.getElem_inj_iff (hP i₁).1).mp (hget_w.trans hg2_eq.symm)
  omega

/-! ### Claim 4.4: Replacing Extreme Cuts by `S_min(G)` / `S_max(G)` (Counterexample + Repair) -/

private def claim44CounterG : Digraph (Fin 3) where
  Adj a b := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)

private instance instDecClaim44CounterG : DecidableRel claim44CounterG.Adj := fun a b => by
  unfold claim44CounterG; dsimp only; infer_instance

/-- **Counterexample to literal Claim 4.4** (`main.tex:914-918`): for maximization measures
`d_sum` and `d_cov`, replacing `S_min(C)` with `S_min(G)` INCREASES `d(C)` (and decreases the
minimization cost `d̂(C)`), contradicting literal `d(C̃) ≤ d(C)`. Witness on `0 → 1 → 2`:
`C = [{(1, 2)}, {(1, 2)}]`, `C̃ = [{(0, 1)}, {(1, 2)}]`, where `d_sum(C) = 0 < 2 = d_sum(C̃)` and
`d_cov(C) = 1 < 2 = d_cov(C̃)`. -/
theorem claim_leftmostGraph_literal_counterexample :
    ∃ (G : Digraph (Fin 3)) (_ : DecidableRel G.Adj) (hst : (0 : Fin 3) ≠ 2)
      (C Ctilde : OrderedMinCutTuple G 0 2 2),
      Ctilde.cuts 0 = leftmostMinCut G hst ∧ Ctilde.cuts 1 = C.cuts 1 ∧
      dSum (fun i => (C.cuts i).edges) < dSum (fun i => (Ctilde.cuts i).edges) ∧
      dCov (fun i => (C.cuts i).edges) < dCov (fun i => (Ctilde.cuts i).edges) := by
  have hst : (0 : Fin 3) ≠ 2 := by decide
  have hp : claim44CounterG.IsDipath 0 2 [0, 1, 2] := by
    refine ⟨by decide, rfl, rfl, ?_⟩
    rw [Digraph.isChain_iff_forall_mem_zip_tail]; decide
  have hS0 : claim44CounterG.outArcs {0} = {(0, 1)} := by decide
  have hS1 : claim44CounterG.outArcs {0, 1} = {(1, 2)} := by decide
  have hX0_cut : IsSTCut claim44CounterG 0 2 {(0, 1)} := by
    rw [← hS0]; exact isSTCut_outArcs claim44CounterG (by decide) (by decide)
  have hX1_cut : IsSTCut claim44CounterG 0 2 {(1, 2)} := by
    rw [← hS1]; exact isSTCut_outArcs claim44CounterG (by decide) (by decide)
  have hlam : minCutSize claim44CounterG 0 2 = 1 := by
    apply le_antisymm
    · exact (minCutSize_le_card hX0_cut).trans (by decide)
    · obtain ⟨Z, hZ⟩ := exists_isMinSTCut claim44CounterG hst
      rw [← hZ.card_eq_minCutSize]
      obtain ⟨e, _, he⟩ := hZ.isSTCut.isArcCut [0, 1, 2] hp
      exact Finset.card_pos.mpr ⟨e, he⟩
  have hX0_min : IsMinSTCut claim44CounterG 0 2 {(0, 1)} :=
    isMinSTCut_iff.mpr ⟨hX0_cut, fun Z hZ => by
      rw [Finset.card_singleton, ← hlam]; exact minCutSize_le_card hZ⟩
  have hX1_min : IsMinSTCut claim44CounterG 0 2 {(1, 2)} :=
    isMinSTCut_iff.mpr ⟨hX1_cut, fun Z hZ => by
      rw [Finset.card_singleton, ← hlam]; exact minCutSize_le_card hZ⟩
  let X0 : MinCut claim44CounterG 0 2 := ⟨{(0, 1)}, hX0_min⟩
  let X1 : MinCut claim44CounterG 0 2 := ⟨{(1, 2)}, hX1_min⟩
  have hX0_eq_left : X0 = leftmostMinCut claim44CounterG hst := by
    apply le_antisymm _ (leftmostMinCut_le hst X0)
    rw [minCut_le_iff_reachSet_subset]
    have hR0 : reachSet claim44CounterG X0.edges 0 = {0} := by
      apply Finset.Subset.antisymm
      · change reachSet claim44CounterG {(0, 1)} 0 ⊆ {0}
        rw [← hS0]; exact reachSet_outArcs_subset claim44CounterG (by decide)
      · intro v hv
        simp only [Finset.mem_singleton] at hv
        subst hv; exact self_mem_reachSet claim44CounterG X0.edges 0
    rw [hR0]
    intro v hv
    simp only [Finset.mem_singleton] at hv
    subst hv; exact self_mem_reachSet claim44CounterG _ 0
  let C : OrderedMinCutTuple claim44CounterG 0 2 2 := ⟨fun _ => X1, fun _ _ _ => le_rfl⟩
  let Ctilde : OrderedMinCutTuple claim44CounterG 0 2 2 :=
    ⟨fun i => if i = 0 then leftmostMinCut claim44CounterG hst else X1, fun a b hab => by
      dsimp only; split_ifs with ha hb hb
      · exact le_rfl
      · exact leftmostMinCut_le hst X1
      · exfalso; fin_cases a <;> fin_cases b <;> simp_all
      · exact le_rfl⟩
  have hC_card : ∀ i : Fin 2, (C.cuts i).edges.card = 1 := fun i => by
    rw [(C.cuts i).isMin.card_eq_minCutSize, hlam]
  have hT_card : ∀ i : Fin 2, (Ctilde.cuts i).edges.card = 1 := fun i => by
    rw [(Ctilde.cuts i).isMin.card_eq_minCutSize, hlam]
  have hT0 : (Ctilde.cuts 0).edges = {(0, 1)} := by
    change (leftmostMinCut claim44CounterG hst).edges = {(0, 1)}; rw [← hX0_eq_left]
  have hT1 : (Ctilde.cuts 1).edges = {(1, 2)} := rfl
  have hdsumHatC : dSumHat (fun i => (C.cuts i).edges) = 1 := by
    rw [← sum_inter_card_eq_dSumHat]
    have : ∀ i : Fin 2, (C.cuts i).edges = {(1, 2)} := fun _ => rfl
    simp only [this, Fin.sum_univ_two, Finset.inter_self, Finset.card_singleton, Finset.sum_const,
      smul_eq_mul, mul_one]
    decide
  have hdsumHatT : dSumHat (fun i => (Ctilde.cuts i).edges) = 0 := by
    rw [← sum_inter_card_eq_dSumHat]
    simp [Fin.sum_univ_two, hT0, hT1]
  have hdsumC : dSum (fun i => (C.cuts i).edges) = 0 := by
    have := dSum_add_two_mul_dSumHat hC_card
    have hch : Nat.choose 2 2 = 1 := rfl
    omega
  have hdsumT : dSum (fun i => (Ctilde.cuts i).edges) = 2 := by
    have := dSum_add_two_mul_dSumHat hT_card
    have hch : Nat.choose 2 2 = 1 := rfl
    omega
  have hdcovHatC : dCovHat (fun i => (C.cuts i).edges) = 1 := by
    rw [dCovHat_eq_sum_superset (Finset.subset_univ _)]
    have hmult : ∀ e : Fin 3 × Fin 3,
        edgeMult (fun i => (C.cuts i).edges) e = if e = (1, 2) then 2 else 0 := fun e => by
      rw [edgeMult_eq_card_filter]
      change (Finset.univ.filter fun _ : Fin 2 => e ∈ ({(1, 2)} : Finset _)).card = _
      by_cases he : e = (1, 2) <;> simp [he]
    simp_rw [hmult]
    decide
  have hdcovHatT : dCovHat (fun i => (Ctilde.cuts i).edges) = 0 := by
    rw [dCovHat_eq_sum_superset (Finset.subset_univ _)]
    have hmult : ∀ e : Fin 3 × Fin 3,
        edgeMult (fun i => (Ctilde.cuts i).edges) e ≤ 1 := fun e => by
      rw [edgeMult_eq_card_filter, Finset.card_filter, Fin.sum_univ_two, hT0, hT1]
      fin_cases e <;> decide
    exact Finset.sum_eq_zero fun e _ => Nat.sub_eq_zero_of_le (hmult e)
  have hdcovC : dCov (fun i => (C.cuts i).edges) = 1 := by
    have := dCov_add_dCovHat hC_card; omega
  have hdcovT : dCov (fun i => (Ctilde.cuts i).edges) = 2 := by
    have := dCov_add_dCovHat hT_card; omega
  exact ⟨claim44CounterG, instDecClaim44CounterG, hst, C, Ctilde, rfl, rfl, by omega, by omega⟩

/-- **Claim 4.4 (repaired)** (`main.tex:916-918`): for any left-right ordered tuple
`C : OrderedMinCutTuple G s t (k + 1)` (`s ≠ t`), replacing the leftmost cut `C.cuts 0` by
`leftmostMinCut G hst` (resp. replacing the rightmost cut `C.cuts (Fin.last k)` by
`rightmostMinCut G hst`) yields a left-right ordered tuple `C̃` that weakly decreases both
minimization objectives `d̂_sum` and `d̂_cov`, and weakly increases both diversity measures `d_sum`
and `d_cov`. -/
theorem claim_leftmostGraph {G : Digraph V} [DecidableRel G.Adj] {s t : V} (hst : s ≠ t)
    {k : ℕ} (C : OrderedMinCutTuple G s t (k + 1)) :
    let CL : OrderedMinCutTuple G s t (k + 1) :=
      ⟨fun i => if i = 0 then leftmostMinCut G hst else C.cuts i, fun a b hab => by
        dsimp only; split_ifs with ha hb hb
        · exact le_rfl
        · exact leftmostMinCut_le hst _
        · exfalso; exact ha (le_antisymm (hb ▸ hab) (Fin.zero_le a))
        · exact C.mono hab⟩
    let CR : OrderedMinCutTuple G s t (k + 1) :=
      ⟨fun i => if i = Fin.last k then rightmostMinCut G hst else C.cuts i, fun a b hab => by
        dsimp only; split_ifs with ha hb hb
        · exact le_rfl
        · exfalso; exact hb (le_antisymm (Fin.le_last b) (ha ▸ hab))
        · exact le_rightmostMinCut hst _
        · exact C.mono hab⟩
    (dSumHat (fun i => (CL.cuts i).edges) ≤ dSumHat (fun i => (C.cuts i).edges) ∧
     dSum (fun i => (C.cuts i).edges) ≤ dSum (fun i => (CL.cuts i).edges) ∧
     dCovHat (fun i => (CL.cuts i).edges) ≤ dCovHat (fun i => (C.cuts i).edges) ∧
     dCov (fun i => (C.cuts i).edges) ≤ dCov (fun i => (CL.cuts i).edges)) ∧
    (dSumHat (fun i => (CR.cuts i).edges) ≤ dSumHat (fun i => (C.cuts i).edges) ∧
     dSum (fun i => (C.cuts i).edges) ≤ dSum (fun i => (CR.cuts i).edges) ∧
     dCovHat (fun i => (CR.cuts i).edges) ≤ dCovHat (fun i => (C.cuts i).edges) ∧
     dCov (fun i => (C.cuts i).edges) ≤ dCov (fun i => (CR.cuts i).edges)) := by
  obtain ⟨P, hP, hdisj⟩ := exists_menger_paths G hst
  -- Shared monotonicity lemma: replacing a single coordinate `r` by `Z` such that every edge of `Z`
  -- appearing in `C_j` (`j ≠ r`) already appears in `C_r` decreases both `dSumHat` and `dCovHat`.
  have hreplace : ∀ (r : Fin (k + 1)) (Z : MinCut G s t),
      (∀ e : V × V, e ∈ Z.edges → (∃ j : Fin (k + 1), j ≠ r ∧ e ∈ (C.cuts j).edges) →
        e ∈ (C.cuts r).edges) →
      let C' : Fin (k + 1) → Finset (V × V) := fun i => if i = r then Z.edges else (C.cuts i).edges
      dSumHat C' ≤ dSumHat (fun i => (C.cuts i).edges) ∧
      dSum (fun i => (C.cuts i).edges) ≤ dSum C' ∧
      dCovHat C' ≤ dCovHat (fun i => (C.cuts i).edges) ∧
      dCov (fun i => (C.cuts i).edges) ≤ dCov C' := by
    intro r Z himp
    let C' : Fin (k + 1) → Finset (V × V) := fun i => if i = r then Z.edges else (C.cuts i).edges
    have hmu_le : ∀ e : V × V, 2 ≤ edgeMult C' e →
        edgeMult C' e ≤ edgeMult (fun i => (C.cuts i).edges) e := by
      intro e he2
      have hcard_split : ∀ f : Fin (k + 1) → Finset (V × V),
          edgeMult f e = (if e ∈ f r then 1 else 0) +
            ∑ j ∈ Finset.univ.erase r, if e ∈ f j then 1 else 0 := fun f => by
        rw [edgeMult_eq_card_filter, Finset.card_filter,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
      have hrest : ∑ j ∈ Finset.univ.erase r, (if e ∈ C' j then 1 else 0) =
          ∑ j ∈ Finset.univ.erase r, (if e ∈ (C.cuts j).edges then 1 else 0) :=
        Finset.sum_congr rfl fun j hj => by simp [C', (Finset.mem_erase.mp hj).1]
      rw [hcard_split C', hcard_split (fun i => (C.cuts i).edges), hrest]
      by_cases heZ : e ∈ Z.edges
      · have hex_other : ∃ j : Fin (k + 1), j ≠ r ∧ e ∈ (C.cuts j).edges := by
          have hpos : 1 ≤ ∑ j ∈ Finset.univ.erase r, if e ∈ (C.cuts j).edges then 1 else 0 := by
            rw [hcard_split C', hrest] at he2
            simp only [C', ↓reduceIte, heZ] at he2
            omega
          have hne : ((Finset.univ.erase r).filter fun j => e ∈ (C.cuts j).edges).Nonempty := by
            rw [← Finset.card_pos, Finset.card_filter]; exact hpos
          obtain ⟨j, hj⟩ := hne
          rw [Finset.mem_filter, Finset.mem_erase] at hj
          exact ⟨j, hj.1.1, hj.2⟩
        have heCr : e ∈ (C.cuts r).edges := himp e heZ hex_other
        simp [C', heZ, heCr]
      · simp [C', heZ]
    have hdsum_hat : dSumHat C' ≤ dSumHat (fun i => (C.cuts i).edges) := by
      rw [dSumHat_eq_sum_superset (Finset.subset_univ _),
        dSumHat_eq_sum_superset (Finset.subset_univ _)]
      refine Finset.sum_le_sum fun e _ => ?_
      by_cases h2 : 2 ≤ edgeMult C' e
      · exact Nat.choose_le_choose 2 (hmu_le e h2)
      · have : (edgeMult C' e).choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
        omega
    have hdcov_hat : dCovHat C' ≤ dCovHat (fun i => (C.cuts i).edges) := by
      rw [dCovHat_eq_sum_superset (Finset.subset_univ _),
        dCovHat_eq_sum_superset (Finset.subset_univ _)]
      refine Finset.sum_le_sum fun e _ => ?_
      by_cases h2 : 2 ≤ edgeMult C' e
      · have := hmu_le e h2; omega
      · omega
    have hcardC' : ∀ i : Fin (k + 1), (C' i).card = minCutSize G s t := fun i => by
      dsimp only [C']; split_ifs
      · exact Z.isMin.card_eq_minCutSize
      · exact (C.cuts i).isMin.card_eq_minCutSize
    have h1 := dSum_add_two_mul_dSumHat hcardC'
    have h2 := dSum_add_two_mul_dSumHat (fun i => (C.cuts i).isMin.card_eq_minCutSize)
    have h3 := dCov_add_dCovHat hcardC'
    have h4 := dCov_add_dCovHat (fun i => (C.cuts i).isMin.card_eq_minCutSize)
    exact ⟨hdsum_hat, by change dSum _ ≤ dSum C'; omega, hdcov_hat,
      by change dCov _ ≤ dCov C'; omega⟩
  constructor
  · have hL := hreplace 0 (leftmostMinCut G hst) fun e heL ⟨j, _, hej⟩ => by
      obtain ⟨pi, hpi⟩ := (minCut_arc_partition hP hdisj (leftmostMinCut G hst).isMin).2 e heL
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hpi
      obtain ⟨_, _, hexL⟩ := cutPathIdx_spec hP hdisj (leftmostMinCut G hst) pi
      obtain ⟨_, _, hex0⟩ := cutPathIdx_spec hP hdisj (C.cuts 0) pi
      obtain ⟨_, _, hexj⟩ := cutPathIdx_spec hP hdisj (C.cuts j) pi
      have h1 := (hexL idx hidx).mp (hget.symm ▸ heL)
      have h2 := (hexj idx hidx).mp (hget.symm ▸ hej)
      have hle1 :=
        ((minCut_le_iff_forall_cutPathIdx_le hP hdisj).mp (leftmostMinCut_le hst (C.cuts 0))) pi
      have hle2 := ((minCut_le_iff_forall_cutPathIdx_le hP hdisj).mp (C.mono (Fin.zero_le j))) pi
      have hidx0 : idx = cutPathIdx hP hdisj (C.cuts 0) pi := by omega
      exact hget ▸ (hex0 idx hidx).mpr hidx0
    simpa [apply_ite MinCut.edges] using hL
  · have hR := hreplace (Fin.last k) (rightmostMinCut G hst) fun e heR ⟨j, _, hej⟩ => by
      obtain ⟨pi, hpi⟩ := (minCut_arc_partition hP hdisj (rightmostMinCut G hst).isMin).2 e heR
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hpi
      obtain ⟨_, _, hexR⟩ := cutPathIdx_spec hP hdisj (rightmostMinCut G hst) pi
      obtain ⟨_, _, hexL⟩ := cutPathIdx_spec hP hdisj (C.cuts (Fin.last k)) pi
      obtain ⟨_, _, hexj⟩ := cutPathIdx_spec hP hdisj (C.cuts j) pi
      have h1 := (hexR idx hidx).mp (hget.symm ▸ heR)
      have h2 := (hexj idx hidx).mp (hget.symm ▸ hej)
      have hle1 := ((minCut_le_iff_forall_cutPathIdx_le hP hdisj).mp (C.mono (Fin.le_last j))) pi
      have hle2 :=
        ((minCut_le_iff_forall_cutPathIdx_le hP hdisj).mp
          (le_rightmostMinCut hst (C.cuts (Fin.last k)))) pi
      have hidxL : idx = cutPathIdx hP hdisj (C.cuts (Fin.last k)) pi := by omega
      exact hget ▸ (hexL idx hidx).mpr hidxL
    simpa [apply_ite MinCut.edges] using hR

/-! ### Residual-Closure Sweeping Algorithm (Algorithm 1) and Lemma 4.5 -/

/-- Residual-graph step relation `resRel G P u v` of the maximum unit flow along `P`:
either a forward non-path arc `(u, v) ∈ E(G) \ E(P)` or a backward path arc `(v, u) ∈ E(P)`. -/
def resRel (G : Digraph V) {lam : ℕ} (P : Fin lam → List V) (u v : V) : Prop :=
  (G.Adj u v ∧ (u, v) ∉ pathArcSet P) ∨ (v, u) ∈ pathArcSet P

/-- Residual closure `resClosure G P A`: all vertices reachable from `A` via `resRel G P`. -/
noncomputable def resClosure (G : Digraph V) {lam : ℕ} (P : Fin lam → List V)
    (A : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun v => ∃ u ∈ A, Relation.ReflTransGen (resRel G P) u v

theorem mem_resClosure {G : Digraph V} {lam : ℕ} {P : Fin lam → List V}
    {A : Finset V} {v : V} :
    v ∈ resClosure G P A ↔ ∃ u ∈ A, Relation.ReflTransGen (resRel G P) u v := by
  classical
  simp [resClosure]

theorem subset_resClosure (G : Digraph V) {lam : ℕ} (P : Fin lam → List V)
    (A : Finset V) : A ⊆ resClosure G P A := fun u hu =>
  mem_resClosure.mpr ⟨u, hu, Relation.ReflTransGen.refl⟩

theorem resClosure_closed {G : Digraph V} {lam : ℕ} {P : Fin lam → List V}
    {A : Finset V} {u v : V} (hu : u ∈ resClosure G P A) (huv : resRel G P u v) :
    v ∈ resClosure G P A := by
  obtain ⟨w, hw, hwu⟩ := mem_resClosure.mp hu
  exact mem_resClosure.mpr ⟨w, hw, hwu.tail huv⟩

theorem resClosure_subset_of_closed {G : Digraph V} {lam : ℕ}
    {P : Fin lam → List V} {A T : Finset V} (hAT : A ⊆ T)
    (hT : ∀ u ∈ T, ∀ v, resRel G P u v → v ∈ T) :
    resClosure G P A ⊆ T := by
  intro v hv
  obtain ⟨u, hu, huv⟩ := mem_resClosure.mp hv
  have huT : u ∈ T := hAT hu
  clear hv
  induction huv with
  | refl => exact huT
  | @tail a b _ hab ih => exact hT a ih b hab

/-- **Picard–Queyranne residual closure characterization**: for any vertex set `S` with `s ∈ S`
and `t ∉ S`, `S` is a minimum `s`–`t` vertex cut of `unitNetwork G s t` if and only if `S` is
closed under `resRel G P`. -/
theorem isMinCut_iff_resRel_closed {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    {P : Fin (minCutSize G s t) → List V}
    (hP : ∀ i, G.IsDipath s t (P i)) (hdisj : Digraph.ArcDisjoint P)
    {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) :
    (unitNetwork G s t).IsMinCut S ↔ ∀ u ∈ S, ∀ v, resRel G P u v → v ∈ S := by
  constructor
  · intro hS u hu v huv
    rcases huv with ⟨hadj, hnp⟩ | hback
    · by_contra hv
      have hout : (u, v) ∈ G.outArcs S := Digraph.mem_outArcs.mpr ⟨hu, hv, hadj⟩
      have hmin : IsMinSTCut G s t (G.outArcs S) := (isMinSTCut_outArcs_iff_isMinCut.mpr hS).1
      exact hnp (mem_pathArcSet.mpr ((minCut_arc_partition hP hdisj hmin).2 _ hout))
    · rw [mem_pathArcSet] at hback
      obtain ⟨i, hi⟩ := hback
      obtain ⟨r, hr, hpre, _⟩ := minVertexCut_path_prefix hP hdisj hS i
      obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hi
      have hzip_len : ((P i).zip (P i).tail).length = (P i).length - 1 := by
        rw [List.length_zip, List.length_tail]; omega
      have hkv : (P i)[k]'(by omega) = v := by
        have := congrArg Prod.fst hget; rwa [getElem_zip_tail hk] at this
      have hku : (P i)[k + 1]'(by omega) = u := by
        have := congrArg Prod.snd hget; rwa [getElem_zip_tail hk] at this
      have hle : k + 1 ≤ r := (hpre (k + 1) (by omega)).mp (hku.symm ▸ hu)
      rw [← hkv, hpre k (by omega)]
      omega
  · intro hcl
    have hsub_P : G.outArcs S ⊆ pathArcSet P := by
      intro e he
      rw [Digraph.mem_outArcs] at he
      by_contra hnp
      exact he.2.1 (hcl e.1 he.1 e.2 (Or.inl ⟨he.2.2, hnp⟩))
    have hcard_path : ∀ i : Fin (minCutSize G s t),
        ((G.outArcs S).filter fun e => e ∈ (P i).zip (P i).tail).card ≤ 1 := by
      intro i
      rw [Finset.card_le_one]
      intro e₁ he₁ e₂ he₂
      rw [Finset.mem_filter] at he₁ he₂
      obtain ⟨k₁, hk₁, hget₁⟩ := List.getElem_of_mem he₁.2
      obtain ⟨k₂, hk₂, hget₂⟩ := List.getElem_of_mem he₂.2
      have hpi := hP i
      have hzip_len : ((P i).zip (P i).tail).length = (P i).length - 1 := by
        rw [List.length_zip, List.length_tail]; omega
      have hback_down : ∀ a b (ha : a < (P i).length) (hb : b < (P i).length),
          a ≤ b → (P i)[b]'hb ∈ S → (P i)[a]'ha ∈ S := by
        intro a b ha hb hab
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
        induction d generalizing b with
        | zero =>
          have : a = b := by omega
          subst this; exact id
        | succ d ih =>
          intro hbS
          have hbm1 : b - 1 < ((P i).zip (P i).tail).length := by omega
          have hmem_arc : ((P i)[b - 1]'(by omega), (P i)[b]'hb) ∈ pathArcSet P := by
            refine mem_pathArcSet.mpr ⟨i, ?_⟩
            have h1 := getElem_zip_tail hbm1
            have heq : b - 1 + 1 = b := by omega
            simp only [heq] at h1
            exact h1 ▸ List.getElem_mem hbm1
          have hprev : (P i)[b - 1]'(by omega) ∈ S := hcl _ hbS _ (Or.inr hmem_arc)
          exact ih (b - 1) (by omega) (by omega) (by omega) hprev
      have hk1_u : (P i)[k₁]'(by omega) ∈ S := by
        have h := congrArg Prod.fst hget₁; rw [getElem_zip_tail hk₁] at h; dsimp only at h
        exact h.symm ▸ (Digraph.mem_outArcs.mp he₁.1).1
      have hk1_v : (P i)[k₁ + 1]'(by omega) ∉ S := by
        have h := congrArg Prod.snd hget₁; rw [getElem_zip_tail hk₁] at h; dsimp only at h
        exact h.symm ▸ (Digraph.mem_outArcs.mp he₁.1).2.1
      have hk2_u : (P i)[k₂]'(by omega) ∈ S := by
        have h := congrArg Prod.fst hget₂; rw [getElem_zip_tail hk₂] at h; dsimp only at h
        exact h.symm ▸ (Digraph.mem_outArcs.mp he₂.1).1
      have hk2_v : (P i)[k₂ + 1]'(by omega) ∉ S := by
        have h := congrArg Prod.snd hget₂; rw [getElem_zip_tail hk₂] at h; dsimp only at h
        exact h.symm ▸ (Digraph.mem_outArcs.mp he₂.1).2.1
      have hkeq : k₁ = k₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hk1_v (hback_down (k₁ + 1) k₂ (by omega) (by omega) (by omega) hk2_u)
        · exact hk2_v (hback_down (k₂ + 1) k₁ (by omega) (by omega) (by omega) hk1_u)
      rw [← hget₁, ← hget₂]; simp [hkeq]
    have hcard_le : (G.outArcs S).card ≤ minCutSize G s t := by
      have hcov : G.outArcs S ⊆ Finset.univ.biUnion fun i =>
          (G.outArcs S).filter fun e => e ∈ (P i).zip (P i).tail := by
        intro e he
        obtain ⟨i, hi⟩ := mem_pathArcSet.mp (hsub_P he)
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨he, hi⟩⟩
      calc (G.outArcs S).card
          ≤ (Finset.univ.biUnion fun i =>
              (G.outArcs S).filter fun e => e ∈ (P i).zip (P i).tail).card :=
            Finset.card_le_card hcov
        _ ≤ ∑ i : Fin (minCutSize G s t),
              ((G.outArcs S).filter fun e => e ∈ (P i).zip (P i).tail).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin (minCutSize G s t), 1 := Finset.sum_le_sum fun i _ => hcard_path i
        _ = minCutSize G s t := by simp
    have hmin : IsMinSTCut G s t (G.outArcs S) :=
      isMinSTCut_iff.mpr ⟨isSTCut_outArcs G hs ht, fun Y hY =>
        hcard_le.trans (minCutSize_le_card hY)⟩
    exact isMinSTCut_outArcs_iff_isMinCut.mp ⟨hmin, hs, ht⟩

/-- One step of the residual-closure sweeping sequence `S_0, S_1, …`:
`sweepVertSet G P s 0 = resClosure G P {s}`, and
`sweepVertSet G P s (i + 1) = resClosure G P (S_i ∪ (G.outArcs S_i).image Prod.snd)`. -/
noncomputable def sweepVertSet (G : Digraph V) [DecidableRel G.Adj] {lam : ℕ}
    (P : Fin lam → List V) (s : V) : ℕ → Finset V
  | 0 => resClosure G P {s}
  | i + 1 =>
    let S := sweepVertSet G P s i
    resClosure G P (S ∪ (G.outArcs S).image Prod.snd)

theorem sweepVertSet_zero (G : Digraph V) [DecidableRel G.Adj] {lam : ℕ}
    (P : Fin lam → List V) (s : V) :
    sweepVertSet G P s 0 = resClosure G P {s} := by rfl

theorem sweepVertSet_succ (G : Digraph V) [DecidableRel G.Adj] {lam : ℕ}
    (P : Fin lam → List V) (s : V) (i : ℕ) :
    sweepVertSet G P s (i + 1) =
      resClosure G P (sweepVertSet G P s i ∪ (G.outArcs (sweepVertSet G P s i)).image Prod.snd) :=
  by rfl

/-- `s ∈ sweepVertSet G P s i` for all `i`. -/
theorem source_mem_sweepVertSet (G : Digraph V) [DecidableRel G.Adj] {lam : ℕ}
    (P : Fin lam → List V) (s : V) (i : ℕ) : s ∈ sweepVertSet G P s i := by
  induction i with
  | zero => exact subset_resClosure G P {s} (Finset.mem_singleton_self s)
  | succ i ih => exact subset_resClosure G P _ (Finset.mem_union_left _ ih)

/-- Each `sweepVertSet G P s i` is closed under `resRel G P`. -/
theorem sweepVertSet_closed (G : Digraph V) [DecidableRel G.Adj] {lam : ℕ}
    (P : Fin lam → List V) (s : V) (i : ℕ) {u v : V}
    (hu : u ∈ sweepVertSet G P s i) (huv : resRel G P u v) :
    v ∈ sweepVertSet G P s i := by
  cases i with
  | zero => exact resClosure_closed hu huv
  | succ i => exact resClosure_closed hu huv

/-- Monotonicity `sweepVertSet G P s i ⊆ sweepVertSet G P s j` for `i ≤ j`. -/
theorem sweepVertSet_mono (G : Digraph V) [DecidableRel G.Adj] {lam : ℕ}
    (P : Fin lam → List V) (s : V) {i j : ℕ} (hij : i ≤ j) :
    sweepVertSet G P s i ⊆ sweepVertSet G P s j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  induction d with
  | zero => exact Finset.Subset.refl _
  | succ d ih =>
    exact ih.trans (Finset.subset_union_left.trans (subset_resClosure G P _))

/-- Termination witness for residual-closure sweeping whenever `0 < minCutSize G s t`. -/
theorem exists_target_mem_sweepVertSet (G : Digraph V) [DecidableRel G.Adj] {s t : V}
    (hlam : 0 < minCutSize G s t) {P : Fin (minCutSize G s t) → List V}
    (hP : ∀ i, G.IsDipath s t (P i)) (hdisj : Digraph.ArcDisjoint P) :
    ∃ i, t ∈ sweepVertSet G P s i := by
  by_contra hnot; push Not at hnot
  have hstrict : ∀ i, (sweepVertSet G P s i).card < (sweepVertSet G P s (i + 1)).card := by
    intro i
    have hsub : sweepVertSet G P s i ⊆ sweepVertSet G P s (i + 1) :=
      sweepVertSet_mono G P s (Nat.le_succ i)
    have hmin_S : (unitNetwork G s t).IsMinCut (sweepVertSet G P s i) :=
      (isMinCut_iff_resRel_closed hP hdisj (source_mem_sweepVertSet G P s i) (hnot i)).mpr
        fun u hu v huv => sweepVertSet_closed G P s i hu huv
    have hmin_X : IsMinSTCut G s t (G.outArcs (sweepVertSet G P s i)) :=
      (isMinSTCut_outArcs_iff_isMinCut.mpr hmin_S).1
    have hne_out : (G.outArcs (sweepVertSet G P s i)).Nonempty :=
      Finset.card_pos.mp (hmin_X.card_eq_minCutSize.symm ▸ hlam)
    obtain ⟨e, he⟩ := hne_out
    have hv_not : e.2 ∉ sweepVertSet G P s i := (Digraph.mem_outArcs.mp he).2.1
    have hv_in : e.2 ∈ sweepVertSet G P s (i + 1) :=
      subset_resClosure G P _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, he, rfl⟩))
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun heq => hv_not (heq ▸ hv_in)⟩)
  have hgrow : ∀ i, i ≤ (sweepVertSet G P s i).card := by
    intro i; induction i with | zero => exact Nat.zero_le _ | succ i ih => have := hstrict i; omega
  have h1 := hgrow (Fintype.card V + 1)
  have h2 : (sweepVertSet G P s (Fintype.card V + 1)).card ≤ Fintype.card V := Finset.card_le_univ _
  omega

/-- Termination index `ℓ` of the residual-closure sweeping algorithm (Algorithm 1): the least
`i` such that `t ∈ sweepVertSet G P s i`. -/
noncomputable def sweepLen (G : Digraph V) [DecidableRel G.Adj] {s t : V}
    (hlam : 0 < minCutSize G s t) (P : Fin (minCutSize G s t) → List V)
    (hP : ∀ i, G.IsDipath s t (P i)) (hdisj : Digraph.ArcDisjoint P) : ℕ := by
  classical
  exact Nat.find (exists_target_mem_sweepVertSet G hlam hP hdisj)

/-- `sweepLen` is positive whenever `s ≠ t`. -/
theorem sweepLen_pos (G : Digraph V) [DecidableRel G.Adj] {s t : V} (hst : s ≠ t)
    (hlam : 0 < minCutSize G s t) {P : Fin (minCutSize G s t) → List V}
    (hP : ∀ i, G.IsDipath s t (P i)) (hdisj : Digraph.ArcDisjoint P) :
    0 < sweepLen G hlam P hP hdisj := by
  classical
  by_contra h0
  have h0' : Nat.find (exists_target_mem_sweepVertSet G hlam hP hdisj) = 0 := by
    change sweepLen G hlam P hP hdisj = 0; omega
  have ht0 : t ∈ sweepVertSet G P s 0 := by
    simpa [h0'] using Nat.find_spec (exists_target_mem_sweepVertSet G hlam hP hdisj)
  obtain ⟨X, hX⟩ := exists_isMinSTCut G hst
  have hT_min := isMinCut_reachSet hX
  have hT_cl := (isMinCut_iff_resRel_closed hP hdisj hT_min.1.1 hT_min.1.2).mp hT_min
  have hsub : sweepVertSet G P s 0 ⊆ reachSet G X s :=
    resClosure_subset_of_closed (Finset.singleton_subset_iff.mpr hT_min.1.1) hT_cl
  exact hT_min.1.2 (hsub ht0)

/-- The `i`-th minimum `s`–`t` cut produced by Algorithm 1 (residual-closure sweeping) for
`i < sweepLen G hlam P hP hdisj`. -/
noncomputable def disjointSweep (G : Digraph V) [DecidableRel G.Adj] {s t : V}
    (hlam : 0 < minCutSize G s t) (P : Fin (minCutSize G s t) → List V)
    (hP : ∀ i, G.IsDipath s t (P i)) (hdisj : Digraph.ArcDisjoint P)
    (i : Fin (sweepLen G hlam P hP hdisj)) : MinCut G s t :=
  have ht_not : t ∉ sweepVertSet G P s i.1 := by
    classical
    exact Nat.find_min (exists_target_mem_sweepVertSet G hlam hP hdisj) i.2
  have hmin_S : (unitNetwork G s t).IsMinCut (sweepVertSet G P s i.1) :=
    (isMinCut_iff_resRel_closed hP hdisj (source_mem_sweepVertSet G P s i.1) ht_not).mpr
      fun u hu v huv => sweepVertSet_closed G P s i.1 hu huv
  ⟨G.outArcs (sweepVertSet G P s i.1), (isMinSTCut_outArcs_iff_isMinCut.mpr hmin_S).1⟩

theorem target_not_mem_sweepVertSet_of_lt (G : Digraph V) [DecidableRel G.Adj] {s t : V}
    (hlam : 0 < minCutSize G s t) {P : Fin (minCutSize G s t) → List V}
    (hP : ∀ i, G.IsDipath s t (P i)) (hdisj : Digraph.ArcDisjoint P)
    {i : ℕ} (hi : i < sweepLen G hlam P hP hdisj) :
    t ∉ sweepVertSet G P s i := by
  classical
  exact Nat.find_min (exists_target_mem_sweepVertSet G hlam hP hdisj) hi

theorem target_mem_sweepVertSet_sweepLen (G : Digraph V) [DecidableRel G.Adj] {s t : V}
    (hlam : 0 < minCutSize G s t) {P : Fin (minCutSize G s t) → List V}
    (hP : ∀ i, G.IsDipath s t (P i)) (hdisj : Digraph.ArcDisjoint P) :
    t ∈ sweepVertSet G P s (sweepLen G hlam P hP hdisj) := by
  classical
  exact Nat.find_spec (exists_target_mem_sweepVertSet G hlam hP hdisj)

theorem disjointSweep_edges (G : Digraph V) [DecidableRel G.Adj] {s t : V}
    (hlam : 0 < minCutSize G s t) {P : Fin (minCutSize G s t) → List V}
    (hP : ∀ i, G.IsDipath s t (P i)) (hdisj : Digraph.ArcDisjoint P)
    (i : Fin (sweepLen G hlam P hP hdisj)) :
    (disjointSweep G hlam P hP hdisj i).edges = G.outArcs (sweepVertSet G P s i.1) := by rfl

/-- Helper: if `S ⊆ T` for a `resRel`-closed mincut `T` and `Disjoint (G.outArcs S) (G.outArcs T)`,
then `resClosure G P (S ∪ heads(G.outArcs S)) ⊆ T`. -/
private theorem sweep_step_subset_of_disjoint {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    {P : Fin (minCutSize G s t) → List V}
    (hP : ∀ i, G.IsDipath s t (P i)) (hdisj : Digraph.ArcDisjoint P)
    {S T : Finset V} (hT : (unitNetwork G s t).IsMinCut T)
    (hST : S ⊆ T) (hdisj_arcs : Disjoint (G.outArcs S) (G.outArcs T)) :
    resClosure G P (S ∪ (G.outArcs S).image Prod.snd) ⊆ T := by
  have hT_cl := (isMinCut_iff_resRel_closed hP hdisj hT.1.1 hT.1.2).mp hT
  refine resClosure_subset_of_closed ?_ hT_cl
  intro v hv
  rcases Finset.mem_union.mp hv with hvS | hvH
  · exact hST hvS
  · obtain ⟨e, heS, rfl⟩ := Finset.mem_image.mp hvH
    have he := Digraph.mem_outArcs.mp heS
    by_contra hvT
    have heT : e ∈ G.outArcs T := Digraph.mem_outArcs.mpr ⟨hST he.1, hvT, he.2.2⟩
    exact Finset.disjoint_left.mp hdisj_arcs heS heT

/-- Helper: for any minimum vertex cut `S` (`G.outArcs S = X`) and `Y : MinCut G s t`,
`S ⊆ reachSet G Y.edges s → X ≤ Y`. -/
private theorem minCut_le_of_vertCut_subset {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    {S : Finset V} (hS : (unitNetwork G s t).IsMinCut S) {Y : MinCut G s t}
    (hsub : S ⊆ reachSet G Y.edges s) :
    (⟨G.outArcs S, (isMinSTCut_outArcs_iff_isMinCut.mpr hS).1⟩ : MinCut G s t) ≤ Y := by
  rw [minCut_le_iff_reachSet_subset]
  exact (reachSet_outArcs_subset G hS.1.1).trans hsub

/-- **Claim 4.6** (`main.tex:973-975`): let `X_i` be the `i`-th minimum `s`–`t` cut found by
Algorithm 1 (`disjointSweep`). Then there is no minimum `s`–`t` cut `Y` that is disjoint from
all earlier cuts `X_0, …, X_{i-1}` and strictly precedes `X_i` on some path (i.e., every such `Y`
satisfies `X_i ≤ Y`, so no edge of `Y` is a strict path predecessor of an edge of `X_i`). -/
theorem claim_leftmostCuts (G : Digraph V) [DecidableRel G.Adj] {s t : V}
    (hlam : 0 < minCutSize G s t) {P : Fin (minCutSize G s t) → List V}
    (hP : ∀ i, G.IsDipath s t (P i)) (hdisj : Digraph.ArcDisjoint P)
    (i : Fin (sweepLen G hlam P hP hdisj)) (Y : MinCut G s t)
    (hY_disj : ∀ j : Fin (sweepLen G hlam P hP hdisj), j < i →
      Disjoint (disjointSweep G hlam P hP hdisj j).edges Y.edges) :
    sweepVertSet G P s i.1 ⊆ reachSet G Y.edges s ∧
      disjointSweep G hlam P hP hdisj i ≤ Y := by
  have hT_min := isMinCut_reachSet Y.isMin
  have hT_cl := (isMinCut_iff_resRel_closed hP hdisj hT_min.1.1 hT_min.1.2).mp hT_min
  have hsub : ∀ m (hm : m ≤ i.1), sweepVertSet G P s m ⊆ reachSet G Y.edges s := by
    intro m
    induction m with
    | zero =>
      intro _
      exact resClosure_subset_of_closed (Finset.singleton_subset_iff.mpr hT_min.1.1) hT_cl
    | succ m ih =>
      intro hm
      have hm_lt : m < sweepLen G hlam P hP hdisj :=
        lt_of_lt_of_le (Nat.lt_succ_self m) (hm.trans i.2.le)
      let jm : Fin (sweepLen G hlam P hP hdisj) := ⟨m, hm_lt⟩
      have hjm_lt : jm < i := Fin.lt_def.mpr (by dsimp [jm]; omega)
      have hprev : sweepVertSet G P s m ⊆ reachSet G Y.edges s := ih (by omega)
      have hdj : Disjoint (G.outArcs (sweepVertSet G P s m))
          (G.outArcs (reachSet G Y.edges s)) := by
        rw [outArcs_reachSet_eq Y.isMin]
        exact hY_disj jm hjm_lt
      exact sweep_step_subset_of_disjoint hP hdisj hT_min hprev hdj
  have hSi : sweepVertSet G P s i.1 ⊆ reachSet G Y.edges s := hsub i.1 le_rfl
  have ht_not : t ∉ sweepVertSet G P s i.1 := by
    classical
    exact Nat.find_min (exists_target_mem_sweepVertSet G hlam hP hdisj) i.2
  have hSi_min : (unitNetwork G s t).IsMinCut (sweepVertSet G P s i.1) :=
    (isMinCut_iff_resRel_closed hP hdisj (source_mem_sweepVertSet G P s i.1) ht_not).mpr
      fun u hu v huv => sweepVertSet_closed G P s i.1 hu huv
  exact ⟨hSi, minCut_le_of_vertCut_subset hSi_min hSi⟩

/-- **Observation 4.7** (`main.tex:981-983`): given any strictly left-right ordered pairwise
disjoint collection `Y : Fin r → MinCut G s t` with `Y 0 = S_min(G)`, `Y (r - 1) = S_max(G)`, and
any left-right ordered collection `X : Fin ℓ → MinCut G s t` with `ℓ < r`, `X 0 = S_min(G)`, and
`(X (ℓ - 1)).edges ∩ (S_max(G)).edges ≠ ∅`, there exist consecutive cuts `X_i, X_{i+1}` and a cut
`Y_j` such that `X_i < Y_j` and `¬ (X_{i+1} ≤ Y_j)` (so `Y_j` contains an arc strictly preceding
an arc of `X_{i+1}` on some Menger path). -/
theorem obs_new (G : Digraph V) [DecidableRel G.Adj] {s t : V} (hst : s ≠ t)
    {r ℓ : ℕ} (hℓ_pos : 0 < ℓ) (hℓ_lt : ℓ < r)
    (Y : Fin r → MinCut G s t) (hY_mono : StrictMono Y)
    (hY_disj : Pairwise fun a b => Disjoint (Y a).edges (Y b).edges)
    (hY_first : Y ⟨0, by omega⟩ = leftmostMinCut G hst)
    (hY_last : Y ⟨r - 1, by omega⟩ = rightmostMinCut G hst)
    (X : Fin ℓ → MinCut G s t)
    (hX_first : X ⟨0, hℓ_pos⟩ = leftmostMinCut G hst)
    (hX_last_inter : ((X ⟨ℓ - 1, by omega⟩).edges ∩ (rightmostMinCut G hst).edges).Nonempty) :
    ∃ (i : Fin ℓ) (hi : i.1 + 1 < ℓ) (j : Fin r),
      X i < Y j ∧ ¬ (X ⟨i.1 + 1, hi⟩ ≤ Y j) := by
  by_contra hnone
  push Not at hnone
  -- Prove by induction on `m < ℓ` that `X m ≤ Y m`!
  have hle_diag : ∀ m (hm : m < ℓ), X ⟨m, hm⟩ ≤ Y ⟨m, by omega⟩ := by
    intro m
    induction m with
    | zero =>
      intro hm; rw [hX_first, hY_first]
    | succ m ih =>
      intro hm
      have hm_lt : m < ℓ := by omega
      have h1 : X ⟨m, hm_lt⟩ ≤ Y ⟨m, by omega⟩ := ih hm_lt
      have h2 : Y ⟨m, by omega⟩ < Y ⟨m + 1, by omega⟩ :=
        hY_mono (Fin.lt_def.mpr (Nat.lt_succ_self m))
      exact hnone ⟨m, hm_lt⟩ hm ⟨m + 1, by omega⟩ (lt_of_le_of_lt h1 h2)
  have hlast_le : X ⟨ℓ - 1, by omega⟩ ≤ Y ⟨ℓ - 1, by omega⟩ := hle_diag (ℓ - 1) (by omega)
  have hlt_r : (⟨ℓ - 1, by omega⟩ : Fin r) < ⟨r - 1, by omega⟩ := Fin.lt_def.mpr (by dsimp; omega)
  have hdisj_last : Disjoint (Y ⟨ℓ - 1, by omega⟩).edges (Y ⟨r - 1, by omega⟩).edges :=
    hY_disj hlt_r.ne
  obtain ⟨e, he⟩ := hX_last_inter
  rw [Finset.mem_inter] at he
  obtain ⟨P, hP, hdisjP⟩ := exists_menger_paths G hst
  obtain ⟨pi, hpi⟩ := (minCut_arc_partition hP hdisjP (rightmostMinCut G hst).isMin).2 e he.2
  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hpi
  obtain ⟨_, _, hexX⟩ := cutPathIdx_spec hP hdisjP (X ⟨ℓ - 1, by omega⟩) pi
  obtain ⟨_, _, hexY⟩ := cutPathIdx_spec hP hdisjP (Y ⟨ℓ - 1, by omega⟩) pi
  obtain ⟨_, _, hexR⟩ := cutPathIdx_spec hP hdisjP (rightmostMinCut G hst) pi
  have h1 := (hexX idx hidx).mp (hget.symm ▸ he.1)
  have h2 := (hexR idx hidx).mp (hget.symm ▸ he.2)
  have hle1 := ((minCut_le_iff_forall_cutPathIdx_le hP hdisjP).mp hlast_le) pi
  have hle2 := ((minCut_le_iff_forall_cutPathIdx_le hP hdisjP).mp
    (le_rightmostMinCut hst (Y ⟨ℓ - 1, by omega⟩))) pi
  have heqY : idx = cutPathIdx hP hdisjP (Y ⟨ℓ - 1, by omega⟩) pi := by omega
  have heY : e ∈ (Y ⟨ℓ - 1, by omega⟩).edges := hget ▸ (hexY idx hidx).mpr heqY
  exact Finset.disjoint_left.mp hdisj_last heY (hY_last.symm ▸ he.2)

/-- **Lemma 4.5 (Correctness of Algorithm 1)** (`main.tex:940-942`): for any digraph `G`, `s ≠ t`,
`0 < minCutSize G s t`, and maximum arc-disjoint family `P`, the collection
`Ĉ = disjointSweep G hlam P hP hdisj` of size `ℓ = sweepLen G hlam P hP hdisj` consists of
pairwise disjoint minimum `s`–`t` cuts satisfying all four Properties (i)–(iv):
- **(i) Maximum cardinality**: every pairwise disjoint family `C : Fin r → MinCut G s t` has
  `r ≤ ℓ`;
- **(ii) Strict left-right order**: `Ĉ` is strictly monotone (`i < j → Ĉ i < Ĉ j`);
- **(iii) Contains leftmost mincut**: `Ĉ 0 = leftmostMinCut G hst`;
- **(iv) Last cut intersects rightmost mincut**:
  `((Ĉ (ℓ - 1)).edges ∩ (rightmostMinCut G hst).edges).Nonempty`. -/
theorem lemma_algorithmCorrectness (G : Digraph V) [DecidableRel G.Adj] {s t : V} (hst : s ≠ t)
    (hlam : 0 < minCutSize G s t) {P : Fin (minCutSize G s t) → List V}
    (hP : ∀ i, G.IsDipath s t (P i)) (hdisj : Digraph.ArcDisjoint P) :
    let ℓ := sweepLen G hlam P hP hdisj
    let Chat := disjointSweep G hlam P hP hdisj
    0 < ℓ ∧
    (Pairwise fun i j : Fin ℓ => Disjoint (Chat i).edges (Chat j).edges) ∧
    (∀ (r : ℕ) (C : Fin r → MinCut G s t),
      (Pairwise fun a b => Disjoint (C a).edges (C b).edges) → r ≤ ℓ) ∧
    StrictMono Chat ∧
    Chat ⟨0, sweepLen_pos G hst hlam hP hdisj⟩ = leftmostMinCut G hst ∧
    ((Chat ⟨ℓ - 1, by have := sweepLen_pos G hst hlam hP hdisj; omega⟩).edges ∩
      (rightmostMinCut G hst).edges).Nonempty := by
  classical
  set ℓ := sweepLen G hlam P hP hdisj
  set Chat := disjointSweep G hlam P hP hdisj
  have hℓ_pos : 0 < ℓ := sweepLen_pos G hst hlam hP hdisj
  -- Disjointness for `i < j`: `(u, v) ∈ Chat i` has `v ∈ S_{i+1} ⊆ S_j`, so `(u, v) ∉ Chat j`.
  have hdisj_lt : ∀ i j : Fin ℓ, i < j → Disjoint (Chat i).edges (Chat j).edges := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro e hei hej
    have hv_in : e.2 ∈ sweepVertSet G P s (i.1 + 1) :=
      subset_resClosure G P _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, hei, rfl⟩))
    have hv_j : e.2 ∈ sweepVertSet G P s j.1 :=
      sweepVertSet_mono G P s (Nat.succ_le_of_lt hij) hv_in
    exact (Digraph.mem_outArcs.mp hej).2.1 hv_j
  have hChat_disj : Pairwise fun i j : Fin ℓ => Disjoint (Chat i).edges (Chat j).edges := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hdisj_lt i j hlt
    · exact (hdisj_lt j i hgt).symm
  -- Property (ii): strict left-right order `i < j → Chat i < Chat j`.
  have hChat_mono : StrictMono Chat := by
    intro i j hij
    have hle : Chat i ≤ Chat j := by
      have ht_not : t ∉ sweepVertSet G P s i.1 :=
        Nat.find_min (exists_target_mem_sweepVertSet G hlam hP hdisj) i.2
      have hSi_min : (unitNetwork G s t).IsMinCut (sweepVertSet G P s i.1) :=
        (isMinCut_iff_resRel_closed hP hdisj (source_mem_sweepVertSet G P s i.1) ht_not).mpr
          fun u hu v huv => sweepVertSet_closed G P s i.1 hu huv
      have hSj_sub : sweepVertSet G P s i.1 ⊆ sweepVertSet G P s j.1 :=
        sweepVertSet_mono G P s hij.le
      -- Also `Chat i ≤ Chat j` directly via `claim_leftmostCuts` or `cutPathIdx`!
      refine (claim_leftmostCuts G hlam hP hdisj i (Chat j) fun k hki =>
        hdisj_lt k j (hki.trans hij)).2
    have hne : Chat i ≠ Chat j := by
      intro heq
      have hne_edges : (Chat i).edges.Nonempty :=
        Finset.card_pos.mp ((Chat i).isMin.card_eq_minCutSize.symm ▸ hlam)
      obtain ⟨e, he⟩ := hne_edges
      exact Finset.disjoint_left.mp (hdisj_lt i j hij) he (heq ▸ he)
    exact lt_of_le_of_ne hle hne
  -- Property (iii): `Chat 0 = leftmostMinCut G hst`.
  have hChat_first : Chat ⟨0, hℓ_pos⟩ = leftmostMinCut G hst :=
    le_antisymm
      (claim_leftmostCuts G hlam hP hdisj ⟨0, hℓ_pos⟩ (leftmostMinCut G hst)
        fun j hj => absurd hj (Nat.not_lt_zero _)).2
      (leftmostMinCut_le hst _)
  -- Property (iv): `(Chat (ℓ - 1)).edges ∩ (rightmostMinCut G hst).edges` is nonempty.
  have hChat_last : ((Chat ⟨ℓ - 1, by omega⟩).edges ∩ (rightmostMinCut G hst).edges).Nonempty := by
    -- Let `Tmax := {v | ¬ ReflTransGen (resRel G P) v t}`: largest `resRel`-closed mincut.
    let Tmax : Finset V := Finset.univ.filter fun v => ¬ Relation.ReflTransGen (resRel G P) v t
    have ht_Tmax : t ∉ Tmax := by simp [Tmax, Relation.ReflTransGen.refl]
    have hs_Tmax : s ∈ Tmax := by
      simp only [Tmax, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hreach
      obtain ⟨X, hX⟩ := exists_isMinSTCut G hst
      have hX_min := isMinCut_reachSet hX
      have hX_cl := (isMinCut_iff_resRel_closed hP hdisj hX_min.1.1 hX_min.1.2).mp hX_min
      have ht_in : t ∈ reachSet G X s := by
        have hsub : resClosure G P {s} ⊆ reachSet G X s :=
          resClosure_subset_of_closed (Finset.singleton_subset_iff.mpr hX_min.1.1) hX_cl
        exact hsub (mem_resClosure.mpr ⟨s, Finset.mem_singleton_self s, hreach⟩)
      exact hX_min.1.2 ht_in
    have hTmax_cl : ∀ u ∈ Tmax, ∀ v, resRel G P u v → v ∈ Tmax := by
      intro u hu v huv
      simp only [Tmax, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      intro hvt; exact hu (Relation.ReflTransGen.head huv hvt)
    have hTmax_min : (unitNetwork G s t).IsMinCut Tmax :=
      (isMinCut_iff_resRel_closed hP hdisj hs_Tmax ht_Tmax).mpr hTmax_cl
    let Rmax : MinCut G s t := ⟨G.outArcs Tmax, (isMinSTCut_outArcs_iff_isMinCut.mpr hTmax_min).1⟩
    have hRmax_eq : Rmax = rightmostMinCut G hst := by
      apply le_antisymm (le_rightmostMinCut hst Rmax)
      -- Every `resRel`-closed set missing `t` is a subset of `Tmax`.
      have hsub_R : reachSet G (rightmostMinCut G hst).edges s ⊆ Tmax := by
        intro v hv
        simp only [Tmax, Finset.mem_filter, Finset.mem_univ, true_and]
        intro hvt
        have hRm := isMinCut_reachSet (rightmostMinCut G hst).isMin
        have hRcl := (isMinCut_iff_resRel_closed hP hdisj hRm.1.1 hRm.1.2).mp hRm
        have ht_in : t ∈ reachSet G (rightmostMinCut G hst).edges s := by
          have hsub : resClosure G P {v} ⊆ reachSet G (rightmostMinCut G hst).edges s :=
            resClosure_subset_of_closed (Finset.singleton_subset_iff.mpr hv) hRcl
          exact hsub (mem_resClosure.mpr ⟨v, Finset.mem_singleton_self v, hvt⟩)
        exact hRm.1.2 ht_in
      -- Since `reachSet (rightmostMinCut)` ⊆ `Tmax`, `rightmostMinCut ≤ Rmax` via `cutPathIdx`!
      rw [minCut_le_iff_forall_cutPathIdx_le hP hdisj]
      intro pi
      obtain ⟨rR, hrR, hpR, heR⟩ := minVertexCut_path_prefix hP hdisj hTmax_min pi
      obtain ⟨hrM, hpM, _⟩ := cutPathIdx_spec hP hdisj (rightmostMinCut G hst) pi
      obtain ⟨_, _, hexR⟩ := cutPathIdx_spec hP hdisj Rmax pi
      have hidxR : cutPathIdx hP hdisj Rmax pi = rR :=
        ((hexR rR hrR).mp ((heR rR hrR).mpr rfl)).symm
      rw [hidxR]
      have hltM : cutPathIdx hP hdisj (rightmostMinCut G hst) pi < (P pi).length := by
        rw [List.length_zip, List.length_tail] at hrM; omega
      have hmemM : (P pi)[cutPathIdx hP hdisj (rightmostMinCut G hst) pi]'hltM ∈
          reachSet G (rightmostMinCut G hst).edges s := (hpM _ hltM).mpr le_rfl
      exact (hpR _ hltM).mp (hsub_R hmemM)
    have ht_not_last : t ∉ sweepVertSet G P s (ℓ - 1) :=
      Nat.find_min (exists_target_mem_sweepVertSet G hlam hP hdisj) (by omega : ℓ - 1 < ℓ)
    have hSlast_sub : sweepVertSet G P s (ℓ - 1) ⊆ Tmax := by
      intro v hv
      simp only [Tmax, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hvt
      have hsub : resClosure G P {v} ⊆ sweepVertSet G P s (ℓ - 1) :=
        resClosure_subset_of_closed (Finset.singleton_subset_iff.mpr hv)
          fun a ha b hab => sweepVertSet_closed G P s (ℓ - 1) ha hab
      exact ht_not_last (hsub (mem_resClosure.mpr ⟨v, Finset.mem_singleton_self v, hvt⟩))
    by_contra hnot
    have hdisj_last : Disjoint (Chat ⟨ℓ - 1, by omega⟩).edges (rightmostMinCut G hst).edges := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      exact Finset.not_nonempty_iff_eq_empty.mp hnot
    rw [← hRmax_eq] at hdisj_last
    have hstep_sub : sweepVertSet G P s ((ℓ - 1) + 1) ⊆ Tmax :=
      sweep_step_subset_of_disjoint hP hdisj hTmax_min hSlast_sub hdisj_last
    have ht_in_ell : t ∈ sweepVertSet G P s ℓ :=
      Nat.find_spec (exists_target_mem_sweepVertSet G hlam hP hdisj)
    rw [show (ℓ - 1) + 1 = ℓ by omega] at hstep_sub
    exact ht_Tmax (hstep_sub ht_in_ell)
  -- Property (i): maximality `r ≤ ℓ` for any pairwise disjoint family `C : Fin r → MinCut G s t`.
  have hChat_max : ∀ (r : ℕ) (C : Fin r → MinCut G s t),
      (Pairwise fun a b => Disjoint (C a).edges (C b).edges) → r ≤ ℓ := by
    intro r C hC_disj
    -- Sort `C` into left-right order via `proposition_leftRightOrder`, preserving disjointness.
    obtain ⟨C', hmult'⟩ := proposition_leftRightOrder C
    have hC'_disj : Pairwise fun a b : Fin r => Disjoint (C'.cuts a).edges (C'.cuts b).edges := by
      intro a b hab
      rw [Finset.disjoint_left]
      intro e hea heb
      have hge2 : 2 ≤ edgeMult (fun i => (C'.cuts i).edges) e := by
        rw [edgeMult_eq_card_filter]
        have hsub : ({a, b} : Finset (Fin r)) ⊆
            Finset.univ.filter fun i => e ∈ (C'.cuts i).edges := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [hea, heb]
        exact (Finset.card_pair hab).symm.trans_le (Finset.card_le_card hsub)
      rw [hmult' e, edgeMult_eq_card_filter] at hge2
      have hgt1 : 1 < (Finset.univ.filter fun i : Fin r => e ∈ (C i).edges).card := by omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt1
      rw [Finset.mem_filter] at hx hy
      exact Finset.disjoint_left.mp (hC_disj hxy) hx.2 hy.2
    by_contra hlt_r
    push Not at hlt_r
    -- Inductively `sweepVertSet G P s m ⊆ reachSet G (C'.cuts ⟨m, _⟩).edges s` for all `m ≤ ℓ`!
    have hsub_C' : ∀ m (hm : m ≤ ℓ),
        sweepVertSet G P s m ⊆ reachSet G (C'.cuts ⟨m, by omega⟩).edges s := by
      intro m
      induction m with
      | zero =>
        intro _
        have hT := isMinCut_reachSet (C'.cuts ⟨0, by omega⟩).isMin
        have hTcl := (isMinCut_iff_resRel_closed hP hdisj hT.1.1 hT.1.2).mp hT
        exact resClosure_subset_of_closed (Finset.singleton_subset_iff.mpr hT.1.1) hTcl
      | succ m ih =>
        intro hm
        have hm_lt : m < ℓ := by omega
        have hprev : sweepVertSet G P s m ⊆ reachSet G (C'.cuts ⟨m, by omega⟩).edges s :=
          ih (by omega)
        have hmono_reach : reachSet G (C'.cuts ⟨m, by omega⟩).edges s ⊆
            reachSet G (C'.cuts ⟨m + 1, by omega⟩).edges s :=
          minCut_le_iff_reachSet_subset.mp (C'.mono (Fin.le_def.mpr (Nat.le_succ m)))
        have hT1 := isMinCut_reachSet (C'.cuts ⟨m + 1, by omega⟩).isMin
        have hT1_cl := (isMinCut_iff_resRel_closed hP hdisj hT1.1.1 hT1.1.2).mp hT1
        refine resClosure_subset_of_closed ?_ hT1_cl
        intro v hv
        rcases Finset.mem_union.mp hv with hvS | hvH
        · exact hmono_reach (hprev hvS)
        · obtain ⟨e, heS, rfl⟩ := Finset.mem_image.mp hvH
          have he := Digraph.mem_outArcs.mp heS
          by_contra hv1
          have hv0 : e.2 ∉ reachSet G (C'.cuts ⟨m, by omega⟩).edges s := fun h =>
            hv1 (hmono_reach h)
          have he0 : e ∈ (C'.cuts ⟨m, by omega⟩).edges := by
            rw [← outArcs_reachSet_eq (C'.cuts ⟨m, by omega⟩).isMin, Digraph.mem_outArcs]
            exact ⟨hprev he.1, hv0, he.2.2⟩
          have he1 : e ∈ (C'.cuts ⟨m + 1, by omega⟩).edges := by
            rw [← outArcs_reachSet_eq (C'.cuts ⟨m + 1, by omega⟩).isMin, Digraph.mem_outArcs]
            exact ⟨hmono_reach (hprev he.1), hv1, he.2.2⟩
          have hne_fin : (⟨m, by omega⟩ : Fin r) ≠ ⟨m + 1, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          exact Finset.disjoint_left.mp (hC'_disj hne_fin) he0 he1
    have ht_in : t ∈ sweepVertSet G P s ℓ :=
      Nat.find_spec (exists_target_mem_sweepVertSet G hlam hP hdisj)
    exact not_mem_reachSet_of_isSTCut (C'.cuts ⟨ℓ, hlt_r⟩).isMin.isSTCut (hsub_C' ℓ le_rfl ht_in)
  exact ⟨hℓ_pos, hChat_disj, hChat_max, hChat_mono, hChat_first, hChat_last⟩

end DisjointMinCuts

end Papers.arxiv_2303_07290
