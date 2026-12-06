module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Grasegger, Jan Legerský, "Flexibility
   and rigidity of frameworks consisting of triangles and parallelograms", arXiv:2305.01570v2,
   https://arxiv.org/abs/2305.01570, DOI: https://doi.org/10.1016/j.comgeo.2023.102055. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2305_01570.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Choose.Basic

/-!
# Algorithm 1 for Computing Angle-Preserving Classes and Complexity Bounds

This file formalizes Subsection 1.1 (Computation) of Grasegger and Legerský's
*Flexibility and rigidity of frameworks consisting of triangles and parallelograms*
(`arXiv:2305.01570v2`):

* `no_induced_K23_of_parallelogramPlacement` and `no_induced_K2s_of_parallelogramPlacement`:
  a graph admitting a parallelogram placement contains no induced $K_{2,s}$ with $s \ge 3$.
* `APAlgState`, `apAlgStep`, `apAlgRun`, and `apAlgRunEarly`: faithful formalization of
  Algorithm 1 (`alg:APclasses`) using a disjoint-set equivalence relation `E`, triple hash
  table `T`, and pair hash table `S`, with and without early termination on a single class.
* `apAlg_correct` and `apAlgEarly_correct`: soundness and completeness showing that Algorithm 1
  computes the exact angle-preserving equivalence relation `APRel G` for every finite simple graph.
* `apAlg_detects_K2s`: running Algorithm 1 without early stopping detects pairs `{u, v}` of
  non-adjacent vertices with at least 3 common neighbors via entries `l ≥ 3` in `S`.
* `apAlg_step_count` and `apAlg_iteration_bound`: the inner loop runs
  $\sum_{w \in V_G} \binom{\deg w}{2} \le (d - 1) m$ times, where $d = \Delta(G)$ and $m = |E_G|$.
-/

public section

namespace Papers.arxiv_2305_01570

/-! ### Absence of Induced $K_{2,s}$ ($s \ge 3$) in Parallelogram Placements -/

section NoInducedK2s

variable {V : Type*}

/-- If $(G, \rho)$ is a parallelogram placement, then $G$ cannot contain five vertices
$u, v, w_1, w_2, w_3$ forming an induced $K_{2,3}$ (in fact, even without requiring
$\neg G.\mathrm{Adj}\ w_2\ w_3$, the two induced 4-cycles $(u, w_1, v, w_2)$ and
$(u, w_1, v, w_3)$ force $\rho(w_2) = \rho(w_3)$, contradicting injectivity of $\rho$). -/
theorem no_induced_K23_of_parallelogramPlacement {G : SimpleGraph V}
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hρ : IsParallelogramPlacement G ρ)
    {u v w₁ w₂ w₃ : V} (huv : u ≠ v) (hnadj : ¬G.Adj u v)
    (hw12 : w₁ ≠ w₂) (hw13 : w₁ ≠ w₃) (hw23 : w₂ ≠ w₃)
    (hnw12 : ¬G.Adj w₁ w₂) (hnw13 : ¬G.Adj w₁ w₃)
    (hu1 : G.Adj u w₁) (hv1 : G.Adj v w₁)
    (hu2 : G.Adj u w₂) (hv2 : G.Adj v w₂)
    (hu3 : G.Adj u w₃) (hv3 : G.Adj v w₃) : False := by
  rw [isParallelogramPlacement_def] at hρ
  have hc12 : IsInducedFourCycle G u w₁ v w₂ := by
    rw [isInducedFourCycle_def, isFourCycle_def]
    exact ⟨⟨huv, hw12, hu1, hv1.symm, hv2, hu2.symm⟩, hnadj, hnw12⟩
  have hc13 : IsInducedFourCycle G u w₁ v w₃ := by
    rw [isInducedFourCycle_def, isFourCycle_def]
    exact ⟨⟨huv, hw13, hu1, hv1.symm, hv3, hu3.symm⟩, hnadj, hnw13⟩
  have hp12 : IsNonDegenerateParallelogram ρ u w₁ v w₂ := hρ.2 u w₁ v w₂ hc12
  have hp13 : IsNonDegenerateParallelogram ρ u w₁ v w₃ := hρ.2 u w₁ v w₃ hc13
  rw [isNonDegenerateParallelogram_def] at hp12 hp13
  have heq : ρ v - ρ w₂ = ρ v - ρ w₃ := hp12.1.symm.trans hp13.1
  have hneg : -ρ w₂ = -ρ w₃ := by
    have hsub : (ρ v - ρ w₂) - ρ v = (ρ v - ρ w₃) - ρ v := congrArg (· - ρ v) heq
    simpa [sub_eq_add_neg, add_assoc, add_left_comm] using hsub
  exact hw23 (hρ.1 (neg_inj.mp hneg))

/-- If $(G, \rho)$ is a parallelogram placement, then $G$ has no induced complete bipartite
subgraph $K_{2,s}$ with $s \ge 3$. -/
theorem no_induced_K2s_of_parallelogramPlacement {G : SimpleGraph V}
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hρ : IsParallelogramPlacement G ρ)
    {u v : V} {S : Finset V} (huv : u ≠ v) (hnadj : ¬G.Adj u v) (hcard : 3 ≤ S.card)
    (hadj : ∀ w ∈ S, G.Adj u w ∧ G.Adj v w)
    (hindep : ∀ w₁ ∈ S, ∀ w₂ ∈ S, ¬G.Adj w₁ w₂) : False := by
  have h2 : 2 < S.card := by omega
  rcases Finset.two_lt_card.mp h2 with ⟨w₁, hw₁, w₂, hw₂, w₃, hw₃, h12, h13, h23⟩
  exact no_induced_K23_of_parallelogramPlacement hρ huv hnadj h12 h13 h23
    (hindep w₁ hw₁ w₂ hw₂) (hindep w₁ hw₁ w₃ hw₃)
    (hadj w₁ hw₁).1 (hadj w₁ hw₁).2
    (hadj w₂ hw₂).1 (hadj w₂ hw₂).2
    (hadj w₃ hw₃).1 (hadj w₃ hw₃).2

end NoInducedK2s

/-! ### Disjoint-Set Merge Operation and Algorithm 1 State -/

section AlgorithmDef

variable {V : Type*}

/-- Merging the equivalence classes of `a` and `b` in a relation `R`. When `R` is an equivalence
relation, `mergeRel R a b` is the smallest equivalence relation extending `R` that relates
`a` and `b`. -/
@[nolint defsWithUnderscore]
def mergeRel {α : Type*} (R : α → α → Prop) (a b x y : α) : Prop :=
  R x y ∨ (R x a ∧ R b y) ∨ (R x b ∧ R a y)

theorem mergeRel_def {α : Type*} (R : α → α → Prop) (a b x y : α) :
    mergeRel R a b x y = (R x y ∨ (R x a ∧ R b y) ∨ (R x b ∧ R a y)) := by rfl

theorem mergeRel_mono {α : Type*} {R : α → α → Prop} {a b x y : α} (h : R x y) :
    mergeRel R a b x y :=
  Or.inl h

theorem mergeRel_pair {α : Type*} {R : α → α → Prop} (hR : Equivalence R) (a b : α) :
    mergeRel R a b a b :=
  Or.inr (Or.inl ⟨hR.refl a, hR.refl b⟩)

theorem mergeRel_equivalence {α : Type*} {R : α → α → Prop} (hR : Equivalence R) (a b : α) :
    Equivalence (mergeRel R a b) where
  refl x := Or.inl (hR.refl x)
  symm := by
    intro x y h
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (hR.symm h)
    · exact Or.inr (Or.inr ⟨hR.symm h2, hR.symm h1⟩)
    · exact Or.inr (Or.inl ⟨hR.symm h2, hR.symm h1⟩)
  trans := by
    intro x y z hxy hyz
    rcases hxy with hxy | ⟨hxa, hby⟩ | ⟨hxb, hay⟩ <;>
      rcases hyz with hyz | ⟨hya, hbz⟩ | ⟨hyb, haz⟩
    · exact Or.inl (hR.trans hxy hyz)
    · exact Or.inr (Or.inl ⟨hR.trans hxy hya, hbz⟩)
    · exact Or.inr (Or.inr ⟨hR.trans hxy hyb, haz⟩)
    · exact Or.inr (Or.inl ⟨hxa, hR.trans hby hyz⟩)
    · exact Or.inr (Or.inl ⟨hxa, hbz⟩)
    · exact Or.inl (hR.trans hxa haz)
    · exact Or.inr (Or.inr ⟨hxb, hR.trans hay hyz⟩)
    · exact Or.inl (hR.trans hxb hbz)
    · exact Or.inr (Or.inr ⟨hxb, haz⟩)

theorem mergeRel_le_of_equiv {α : Type*} {R Q : α → α → Prop} (hQ : Equivalence Q)
    (hRQ : ∀ x y, R x y → Q x y) {a b : α} (hab : Q a b) :
    ∀ x y, mergeRel R a b x y → Q x y := by
  intro x y h
  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hRQ x y h
  · exact hQ.trans (hRQ x a h1) (hQ.trans hab (hRQ b y h2))
  · exact hQ.trans (hRQ x b h1) (hQ.trans (hQ.symm hab) (hRQ a y h2))

/-- The edge element in `G.edgeSet` determined by an adjacency `G.Adj u v`. -/
@[nolint defsWithUnderscore]
def adjEdge (G : SimpleGraph V) {u v : V} (h : G.Adj u v) : G.edgeSet :=
  ⟨s(u, v), G.mem_edgeSet.mpr h⟩

theorem adjEdge_def (G : SimpleGraph V) {u v : V} (h : G.Adj u v) :
    adjEdge G h = ⟨s(u, v), G.mem_edgeSet.mpr h⟩ := by rfl

theorem adjEdge_symm (G : SimpleGraph V) {u v : V} (h : G.Adj u v) :
    adjEdge G h.symm = adjEdge G h :=
  Subtype.ext Sym2.eq_swap

/-- Set-encoded version of `mergeRel` for storing binary relations in structures without
triggering `linter.structurePropField`. -/
@[nolint defsWithUnderscore]
def mergeRelSet {α : Type*} (S : Set (α × α)) (a b : α) : Set (α × α) :=
  { p | mergeRel (fun x y ↦ (x, y) ∈ S) a b p.1 p.2 }

theorem mergeRelSet_mono {α : Type*} {S : Set (α × α)} {a b x y : α} (h : (x, y) ∈ S) :
    (x, y) ∈ mergeRelSet S a b :=
  Or.inl h

/-- The mutable state maintained by the angle-preserving class computation:
* `relSet`: the equivalence relation on $E_G$ represented by the disjoint-set structure $E$,
* `triples`: the hash table $T$ storing vertex triples $\{u, v, w\}$,
* `pairs`: the hash table $S$ mapping $\{u, v\} \mapsto (w', \ell)$. -/
structure APAlgState (G : SimpleGraph V) [DecidableEq V] where
  /-- Current disjoint-set equivalence relation $E$ on edges of $G$, stored as a pair set. -/
  relSet : Set (G.edgeSet × G.edgeSet)
  /-- Hash table $T$ of visited triples $\{u, v, w\}$. -/
  triples : Finset (Finset V)
  /-- Hash table $S$ mapping unordered pairs $\{u, v\}$ to $(w', \ell)$. -/
  pairs : Sym2 V → Option (V × ℕ)

attribute [nolint defsWithUnderscore] APAlgState.relSet APAlgState.triples APAlgState.pairs

/-- View the equivalence relation stored in `APAlgState` as a binary relation. -/
@[nolint defsWithUnderscore]
abbrev APAlgState.rel {G : SimpleGraph V} [DecidableEq V] (st : APAlgState G) :
    G.edgeSet → G.edgeSet → Prop :=
  fun e₁ e₂ ↦ (e₁, e₂) ∈ st.relSet

/-- Initial state of the angle-preserving class algorithm: singleton classes on $E_G$ and empty
hash tables $T$ and $S$. -/
@[nolint defsWithUnderscore]
def apAlgInit (G : SimpleGraph V) [DecidableEq V] : APAlgState G where
  relSet := { p | p.1 = p.2 }
  triples := ∅
  pairs := fun _ ↦ none

/-- One execution of the inner-loop body for vertex $w$ and
distinct neighbors $u, v$ of $w$. -/
@[nolint defsWithUnderscore]
def apAlgStep (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (st : APAlgState G) (w u v : V) (hu : G.Adj w u) (hv : G.Adj w v) : APAlgState G :=
  if ({u, v, w} : Finset V) ∈ st.triples then
    let rel' :=
      if huv : G.Adj u v then
        mergeRelSet (mergeRelSet st.relSet (adjEdge G huv) (adjEdge G hv.symm))
          (adjEdge G hv.symm) (adjEdge G hu.symm)
      else
        st.relSet
    { st with relSet := rel' }
  else
    let triples' := insert ({u, v, w} : Finset V) st.triples
    match st.pairs s(u, v) with
    | none =>
      { relSet := st.relSet
        triples := triples'
        pairs := fun p ↦ if p = s(u, v) then some (w, 1) else st.pairs p }
    | some (w', l) =>
      let rel1 :=
        if h' : G.Adj w' u ∧ G.Adj w' v then
          mergeRelSet (mergeRelSet st.relSet (adjEdge G hu.symm) (adjEdge G h'.2.symm))
            (adjEdge G hv.symm) (adjEdge G h'.1.symm)
        else
          st.relSet
      let rel2 :=
        if l = 2 then
          mergeRelSet rel1 (adjEdge G hu.symm) (adjEdge G hv.symm)
        else
          rel1
      { relSet := rel2
        triples := triples'
        pairs := fun p ↦ if p = s(u, v) then some (w', l + 1) else st.pairs p }

/-- Safe wrapper applying `apAlgStep` to a raw triple `(w, u, v)` when `u, v` are distinct
neighbors of `w`. -/
@[nolint defsWithUnderscore]
def apAlgStepRaw (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (st : APAlgState G) (t : V × V × V) : APAlgState G :=
  if h : G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2 ∧ t.2.1 ≠ t.2.2 then
    apAlgStep G st t.1 t.2.1 t.2.2 h.1 h.2.1
  else
    st

/-- All unordered pairs of distinct elements drawn from a list `l`, preserving list order so
that every unordered pair `{u, v}` from a `Nodup` list appears exactly once. -/
@[nolint defsWithUnderscore]
def unorderedPairs : List V → List (V × V)
  | [] => []
  | u :: rest => rest.map (fun v ↦ (u, v)) ++ unorderedPairs rest

/-- The flattened iteration schedule of the nested vertex-and-pair loops for a
vertex ordering `vs` and adjacency lists `adj`. -/
@[nolint defsWithUnderscore]
def apAlgSchedule (vs : List V) (adj : V → List V) : List (V × V × V) :=
  vs.flatMap (fun w ↦ (unorderedPairs (adj w)).map (fun p ↦ (w, p.1, p.2)))

/-- Running the angle-preserving class algorithm without early stopping over a step list. -/
@[nolint defsWithUnderscore]
def apAlgRunList (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (steps : List (V × V × V)) (st : APAlgState G) : APAlgState G :=
  steps.foldl (apAlgStepRaw G) st

/-- Running the angle-preserving class algorithm without early stopping. -/
@[nolint defsWithUnderscore]
def apAlgRun (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (vs : List V) (adj : V → List V) : APAlgState G :=
  apAlgRunList G (apAlgSchedule vs adj) (apAlgInit G)

/-- Predicate stating that the disjoint-set structure $E$ has collapsed to a single
equivalence class. -/
@[nolint defsWithUnderscore]
def IsSingleClass (G : SimpleGraph V) (R : G.edgeSet → G.edgeSet → Prop) : Prop :=
  ∀ e₁ e₂ : G.edgeSet, R e₁ e₂

theorem isSingleClass_def (G : SimpleGraph V) (R : G.edgeSet → G.edgeSet → Prop) :
    IsSingleClass G R = (∀ e₁ e₂ : G.edgeSet, R e₁ e₂) := by rfl

/-- Running the angle-preserving class algorithm with early stopping over a step list. -/
@[nolint defsWithUnderscore]
noncomputable def apAlgRunListEarly (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] :
    List (V × V × V) → APAlgState G → APAlgState G
  | [], st => st
  | t :: rest, st =>
    let st' := apAlgStepRaw G st t
    @ite _ (IsSingleClass G st'.rel) (Classical.propDecidable _) st'
      (apAlgRunListEarly G rest st')

/-- Running the angle-preserving class algorithm with early termination on a single class. -/
@[nolint defsWithUnderscore]
noncomputable def apAlgRunEarly (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (vs : List V) (adj : V → List V) : APAlgState G :=
  apAlgRunListEarly G (apAlgSchedule vs adj) (apAlgInit G)

end AlgorithmDef

/-! ### Schedule Properties and Loop Invariant -/

section Correctness

variable {V : Type*}

private theorem unorderedPairs_length (l : List V) :
    (unorderedPairs l).length = l.length.choose 2 := by
  induction l with
  | nil => simp [unorderedPairs]
  | cons u rest ih =>
    simp only [unorderedPairs, List.length_append, List.length_map, ih, List.length_cons]
    rw [Nat.choose_succ_succ, Nat.choose_one_right]

private theorem mem_unorderedPairs_imp {l : List V} (hl : l.Nodup) {u v : V}
    (h : (u, v) ∈ unorderedPairs l) : u ∈ l ∧ v ∈ l ∧ u ≠ v := by
  induction l with
  | nil => simp [unorderedPairs] at h
  | cons a rest ih =>
    rw [List.nodup_cons] at hl
    simp only [unorderedPairs, List.mem_append, List.mem_map] at h
    rcases h with ⟨b, hb, heq⟩ | hrest
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      refine ⟨List.mem_cons_self, List.mem_cons_of_mem a hb, ?_⟩
      rintro rfl
      exact hl.1 hb
    · rcases ih hl.2 hrest with ⟨hu, hv, hne⟩
      exact ⟨List.mem_cons_of_mem a hu, List.mem_cons_of_mem a hv, hne⟩

private theorem mem_unorderedPairs_of_ne {l : List V} {u v : V}
    (hu : u ∈ l) (hv : v ∈ l) (hne : u ≠ v) :
    (u, v) ∈ unorderedPairs l ∨ (v, u) ∈ unorderedPairs l := by
  induction l with
  | nil => simp at hu
  | cons a rest ih =>
    simp only [unorderedPairs, List.mem_append, List.mem_map]
    rcases List.mem_cons.mp hu with rfl | hu' <;>
      rcases List.mem_cons.mp hv with rfl | hv'
    · exact (hne rfl).elim
    · exact Or.inl (Or.inl ⟨v, hv', rfl⟩)
    · exact Or.inr (Or.inl ⟨u, hu', rfl⟩)
    · rcases ih hu' hv' with h1 | h2
      · exact Or.inl (Or.inr h1)
      · exact Or.inr (Or.inr h2)

private theorem nodup_map_sym2_unorderedPairs {l : List V} (hl : l.Nodup) :
    ((unorderedPairs l).map (fun p ↦ s(p.1, p.2))).Nodup := by
  induction l with
  | nil => simp [unorderedPairs]
  | cons a rest ih =>
    rw [List.nodup_cons] at hl
    simp only [unorderedPairs, List.map_append, List.map_map]
    rw [List.nodup_append]
    refine ⟨?_, ih hl.2, ?_⟩
    · rw [List.nodup_map_iff_inj_on hl.2]
      intro x hx y hy hxy
      simp only [Function.comp_apply] at hxy
      rcases Sym2.eq_iff.mp hxy with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exact (hl.1 (h1 ▸ hy)).elim
    · intro p hp1 p' hp2 hpq
      subst hpq
      simp only [List.mem_map, Function.comp_apply] at hp1 hp2
      rcases hp1 with ⟨b, hb, rfl⟩
      rcases hp2 with ⟨q, hq, hqeq⟩
      rcases mem_unorderedPairs_imp hl.2 hq with ⟨hq1, hq2, _⟩
      have ha_mem : a ∈ s(q.1, q.2) := by
        rw [hqeq]
        exact Sym2.mem_mk_left a b
      rcases Sym2.mem_iff.mp ha_mem with h1 | h2
      · exact hl.1 (h1 ▸ hq1)
      · exact hl.1 (h2 ▸ hq2)

/-- Structural validity of a list of steps: every triple `(w, u, v)` consists of distinct
neighbors `u, v` of `w`, and no pair `(w, {u, v})` is visited more than once. -/
private def ValidSchedule (G : SimpleGraph V) (steps : List (V × V × V)) : Prop :=
  (∀ t ∈ steps, G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2 ∧ t.2.1 ≠ t.2.2) ∧
    (steps.map (fun t ↦ (t.1, s(t.2.1, t.2.2)))).Nodup

private theorem validSchedule_apAlgSchedule {G : SimpleGraph V}
    {vs : List V} (hvs : vs.Nodup) {adj : V → List V}
    (hadj_nodup : ∀ w, (adj w).Nodup)
    (hadj_mem : ∀ w x, x ∈ adj w ↔ G.Adj w x) :
    ValidSchedule G (apAlgSchedule vs adj) := by
  constructor
  · intro t ht
    simp only [apAlgSchedule, List.mem_flatMap, List.mem_map] at ht
    rcases ht with ⟨w, _, p, hp, rfl⟩
    rcases mem_unorderedPairs_imp (hadj_nodup w) hp with ⟨h1, h2, hne⟩
    exact ⟨(hadj_mem w p.1).mp h1, (hadj_mem w p.2).mp h2, hne⟩
  · simp only [apAlgSchedule]
    induction vs with
    | nil => simp
    | cons w rest ih =>
      rw [List.nodup_cons] at hvs
      simp only [List.flatMap_cons, List.map_append, List.map_map]
      rw [List.nodup_append]
      refine ⟨?_, ih hvs.2, ?_⟩
      · have hnd := nodup_map_sym2_unorderedPairs (hadj_nodup w)
        have hcomp :
            ((unorderedPairs (adj w)).map
              ((fun t : V × V × V ↦ (t.1, s(t.2.1, t.2.2))) ∘
                fun p : V × V ↦ (w, p.1, p.2))) =
            ((unorderedPairs (adj w)).map (fun p : V × V ↦ s(p.1, p.2))).map
              (fun q : Sym2 V ↦ (w, q)) := by
          simp [List.map_map, Function.comp_def]
        rw [hcomp]
        exact hnd.map (fun _ _ h ↦ (Prod.mk.inj h).2)
      · intro x hx1 y hy2 hxy
        subst hxy
        simp only [List.mem_map, Function.comp_apply] at hx1
        rcases hx1 with ⟨p, _, rfl⟩
        rcases List.mem_map.mp hy2 with ⟨t, ht, hxeq⟩
        rcases List.mem_flatMap.mp ht with ⟨w', hw', htm⟩
        rcases List.mem_map.mp htm with ⟨q, _, rfl⟩
        exact hvs.1 ((Prod.mk.inj hxeq).1 ▸ hw')

private theorem complete_apAlgSchedule {G : SimpleGraph V}
    {vs : List V} (hvs_mem : ∀ w, w ∈ vs) {adj : V → List V}
    (hadj_mem : ∀ w x, x ∈ adj w ↔ G.Adj w x)
    {w u v : V} (hu : G.Adj w u) (hv : G.Adj w v) (hne : u ≠ v) :
    (w, u, v) ∈ apAlgSchedule vs adj ∨ (w, v, u) ∈ apAlgSchedule vs adj := by
  rcases mem_unorderedPairs_of_ne ((hadj_mem w u).mpr hu) ((hadj_mem w v).mpr hv) hne with h | h
  · left
    simp only [apAlgSchedule, List.mem_flatMap, List.mem_map]
    exact ⟨w, hvs_mem w, (u, v), h, rfl⟩
  · right
    simp only [apAlgSchedule, List.mem_flatMap, List.mem_map]
    exact ⟨w, hvs_mem w, (v, u), h, rfl⟩

/-- Predicate recording that vertex `w` has already processed the unordered pair `p` in `done`. -/
private def Processed (done : List (V × V × V)) (w : V) (p : Sym2 V) : Prop :=
  ∃ u v, (w, u, v) ∈ done ∧ s(u, v) = p

private theorem processed_nil (w : V) (p : Sym2 V) : ¬Processed ([] : List (V × V × V)) w p := by
  rintro ⟨u, v, h, _⟩
  simp at h

private theorem processed_append_singleton {done : List (V × V × V)} {t : V × V × V}
    {w : V} {p : Sym2 V} :
    Processed (done ++ [t]) w p ↔ Processed done w p ∨ (w = t.1 ∧ p = s(t.2.1, t.2.2)) := by
  constructor
  · rintro ⟨u, v, hmem, hp⟩
    rw [List.mem_append, List.mem_singleton] at hmem
    rcases hmem with h | h
    · exact Or.inl ⟨u, v, h, hp⟩
    · rcases t with ⟨w₀, u₀, v₀⟩
      have h1 : w = w₀ := congrArg Prod.fst h
      have h2 : u = u₀ := congrArg (fun x ↦ x.2.1) h
      have h3 : v = v₀ := congrArg (fun x ↦ x.2.2) h
      exact Or.inr ⟨h1, by rw [← hp, h2, h3]⟩
  · rintro (⟨u, v, hmem, hp⟩ | ⟨rfl, rfl⟩)
    · exact ⟨u, v, List.mem_append_left _ hmem, hp⟩
    · exact ⟨t.2.1, t.2.2, List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl⟩

private theorem finset_triple_eq_imp_adj {G : SimpleGraph V} [DecidableEq V]
    {w₀ u₀ v₀ w u v : V}
    (hu₀ : G.Adj w₀ u₀) (hv₀ : G.Adj w₀ v₀)
    (hu : G.Adj w u) (hv : G.Adj w v) (hne : u ≠ v)
    (heq : ({u₀, v₀, w₀} : Finset V) = {u, v, w})
    (hdiff : w₀ ≠ w ∨ s(u₀, v₀) ≠ s(u, v)) :
    G.Adj u v := by
  have hw₀_mem : w₀ ∈ ({u, v, w} : Finset V) := by
    rw [← heq]
    simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw₀_mem
  rcases hw₀_mem with hw₀u | hw₀v | hw₀w
  · subst hw₀u
    have hv_mem : v ∈ ({u₀, v₀, w₀} : Finset V) := by rw [heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv_mem
    rcases hv_mem with rfl | rfl | hvw₀
    · exact hu₀
    · exact hv₀
    · exact (hne hvw₀.symm).elim
  · subst hw₀v
    have hu_mem : u ∈ ({u₀, v₀, w₀} : Finset V) := by rw [heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
    rcases hu_mem with rfl | rfl | huw₀
    · exact hu₀.symm
    · exact hv₀.symm
    · exact (hne huw₀).elim
  · subst hw₀w
    exfalso
    rcases hdiff with hne | hsne
    · exact hne rfl
    · apply hsne
      have hu₀_mem : u₀ ∈ ({u, v, w₀} : Finset V) := by rw [← heq]; simp
      have hv₀_mem : v₀ ∈ ({u, v, w₀} : Finset V) := by rw [← heq]; simp
      have hu_mem : u ∈ ({u₀, v₀, w₀} : Finset V) := by rw [heq]; simp
      have hv_mem : v ∈ ({u₀, v₀, w₀} : Finset V) := by rw [heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu₀_mem hv₀_mem hu_mem hv_mem
      have hne_u₀ : u₀ ≠ w₀ := G.ne_of_adj hu₀.symm
      have hne_v₀ : v₀ ≠ w₀ := G.ne_of_adj hv₀.symm
      have hne_u : u ≠ w₀ := G.ne_of_adj hu.symm
      have hne_v : v ≠ w₀ := G.ne_of_adj hv.symm
      rcases hu₀_mem with rfl | rfl | h
      · rcases hv_mem with hv_eq | rfl | h'
        · rcases hv₀_mem with rfl | rfl | h''
          · rw [hv_eq]
          · rfl
          · exact (hne_v₀ h'').elim
        · rfl
        · exact (hne_v h').elim
      · rcases hu_mem with hu_eq | rfl | h'
        · rcases hv₀_mem with rfl | rfl | h''
          · exact Sym2.eq_swap
          · rw [hu_eq]
          · exact (hne_v₀ h'').elim
        · exact Sym2.eq_swap
        · exact (hne_u h').elim
      · exact (hne_u₀ h).elim

private theorem apRel_common_three_neighbors {G : SimpleGraph V}
    {u v w₁ w₂ w₃ : V} (huv : u ≠ v)
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃)
    (hu1 : G.Adj w₁ u) (hv1 : G.Adj w₁ v)
    (hu2 : G.Adj w₂ u) (hv2 : G.Adj w₂ v)
    (hu3 : G.Adj w₃ u) (hv3 : G.Adj w₃ v) :
    APRel G (adjEdge G hu3.symm) (adjEdge G hv3.symm) := by
  have hc13 : IsFourCycle G u w₃ v w₁ := by
    rw [isFourCycle_def]; exact ⟨huv, h13.symm, hu3.symm, hv3, hv1.symm, hu1⟩
  have hc12 : IsFourCycle G v w₁ u w₂ := by
    rw [isFourCycle_def]; exact ⟨huv.symm, h12, hv1.symm, hu1, hu2.symm, hv2⟩
  have hc23 : IsFourCycle G u w₂ v w₃ := by
    rw [isFourCycle_def]; exact ⟨huv, h23, hu2.symm, hv2, hv3.symm, hu3⟩
  have hr1 : APRel G (adjEdge G hu3.symm) (adjEdge G hv1.symm) := by
    apply APRel.of_par; rw [parRel_def]; exact ⟨u, w₃, v, w₁, hc13, rfl, rfl⟩
  have hr2 : APRel G (adjEdge G hv1.symm) (adjEdge G hu2.symm) := by
    apply APRel.of_par; rw [parRel_def]; exact ⟨v, w₁, u, w₂, hc12, rfl, rfl⟩
  have hr3 : APRel G (adjEdge G hu2.symm) (adjEdge G hv3.symm) := by
    apply APRel.of_par; rw [parRel_def]; exact ⟨u, w₂, v, w₃, hc23, rfl, rfl⟩
  exact hr1.trans (hr2.trans hr3)

/-- Main loop invariant maintained by the angle-preserving class algorithm after processing
prefix `done` of a valid schedule. -/
private structure APAlgInv (G : SimpleGraph V) [DecidableEq V]
    (done : List (V × V × V)) (st : APAlgState G) : Prop where
  rel_equiv : Equivalence st.rel
  rel_sound : ∀ e₁ e₂, st.rel e₁ e₂ → APRel G e₁ e₂
  triples_iff : ∀ t : Finset V, t ∈ st.triples ↔ ∃ w u v, (w, u, v) ∈ done ∧ t = {u, v, w}
  pairs_sound : ∀ u v w' l, st.pairs s(u, v) = some (w', l) →
    u ≠ v ∧ G.Adj w' u ∧ G.Adj w' v ∧ Processed done w' s(u, v) ∧ 1 ≤ l
  pairs_ge_two : ∀ u v w' l, st.pairs s(u, v) = some (w', l) → 2 ≤ l →
    ∃ w₂, w₂ ≠ w' ∧ G.Adj w₂ u ∧ G.Adj w₂ v ∧ Processed done w₂ s(u, v)
  pairs_nonadj_some : ∀ u v, ¬G.Adj u v → (∃ w, Processed done w s(u, v)) →
    ∃ w' l, st.pairs s(u, v) = some (w', l) ∧
      l = (done.filter (fun t ↦ s(t.2.1, t.2.2) = s(u, v))).length ∧
      (∀ w (hu : G.Adj w u) (hv : G.Adj w v) (hu' : G.Adj w' u) (hv' : G.Adj w' v),
        Processed done w s(u, v) → w ≠ w' →
        st.rel (adjEdge G hu.symm) (adjEdge G hv'.symm) ∧
        st.rel (adjEdge G hv.symm) (adjEdge G hu'.symm)) ∧
      (3 ≤ l → ∀ (hu' : G.Adj w' u) (hv' : G.Adj w' v),
        st.rel (adjEdge G hu'.symm) (adjEdge G hv'.symm))
  pairs_nonadj_none : ∀ u v, ¬G.Adj u v → (¬∃ w, Processed done w s(u, v)) →
    st.pairs s(u, v) = none
  tri_merged : ∀ a b c (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a),
    (∃ t₁ t₂ : V × V × V, t₁ ∈ done ∧ t₂ ∈ done ∧ t₁.1 ≠ t₂.1 ∧
      ({t₁.2.1, t₁.2.2, t₁.1} : Finset V) = {a, b, c} ∧
      ({t₂.2.1, t₂.2.2, t₂.1} : Finset V) = {a, b, c}) →
    st.rel (adjEdge G hab) (adjEdge G hbc) ∧ st.rel (adjEdge G hbc) (adjEdge G hca)

private theorem apAlgInv_init (G : SimpleGraph V) [DecidableEq V] :
    APAlgInv G [] (apAlgInit G) where
  rel_equiv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩
  rel_sound := by
    intro e₁ e₂ h
    change e₁ = e₂ at h
    rw [h]
    exact APRel.refl G e₂
  triples_iff := by
    intro t
    simp [apAlgInit]
  pairs_sound := by
    intro u v w' l h
    simp [apAlgInit] at h
  pairs_ge_two := by
    intro u v w' l h
    simp [apAlgInit] at h
  pairs_nonadj_some := by
    intro u v _ ⟨w, hw⟩
    exact (processed_nil w s(u, v) hw).elim
  pairs_nonadj_none := by
    intro u v _ _
    rfl
  tri_merged := by
    intro a b c _ _ _ ⟨t₁, _, ht₁, _⟩
    simp at ht₁

private theorem apAlgStep_rel_mono {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
    {st : APAlgState G} {w u v : V} (hu : G.Adj w u) (hv : G.Adj w v)
    {e₁ e₂ : G.edgeSet} (h : st.rel e₁ e₂) :
    (apAlgStep G st w u v hu hv).rel e₁ e₂ := by
  by_cases htri : ({u, v, w} : Finset V) ∈ st.triples
  · simp only [APAlgState.rel, apAlgStep, htri, ↓reduceIte]
    by_cases huv : G.Adj u v
    · simp only [huv, ↓reduceDIte]
      exact mergeRel_mono (mergeRel_mono h)
    · simp only [huv, ↓reduceDIte]
      exact h
  · simp only [APAlgState.rel, apAlgStep, htri, ↓reduceIte]
    cases hpair : st.pairs s(u, v) with
    | none => exact h
    | some wl =>
      rcases wl with ⟨w', l⟩
      dsimp only
      have h1 : (e₁, e₂) ∈ (if h' : G.Adj w' u ∧ G.Adj w' v then
          mergeRelSet (mergeRelSet st.relSet (adjEdge G hu.symm) (adjEdge G h'.2.symm))
            (adjEdge G hv.symm) (adjEdge G h'.1.symm)
        else st.relSet) := by
        split
        · exact mergeRel_mono (mergeRel_mono h)
        · exact h
      by_cases hl2 : l = 2
      · simp only [hl2, ↓reduceIte]
        exact mergeRelSet_mono h1
      · simp only [hl2, ↓reduceIte]
        exact h1

private theorem apAlgInv_step {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
    {done : List (V × V × V)} {st : APAlgState G} {w u v : V}
    (hinv : APAlgInv G done st)
    (hvalid : ValidSchedule G (done ++ [(w, u, v)])) :
    APAlgInv G (done ++ [(w, u, v)]) (apAlgStepRaw G st (w, u, v)) := by
  have hmem_new : (w, u, v) ∈ done ++ [(w, u, v)] :=
    List.mem_append_right _ (List.mem_singleton.mpr rfl)
  rcases hvalid.1 (w, u, v) hmem_new with ⟨hu, hv, hne⟩
  have hstep_eq : apAlgStepRaw G st (w, u, v) = apAlgStep G st w u v hu hv := by
    rw [apAlgStepRaw]
    split
    · rfl
    · rename_i hneg; exact (hneg ⟨hu, hv, hne⟩).elim
  rw [hstep_eq]
  have hnot_proc : ¬Processed done w s(u, v) := by
    rintro ⟨u₀, v₀, hmem₀, hsym⟩
    have hnd := hvalid.2
    rw [List.map_append, List.map_singleton, List.nodup_append] at hnd
    have hne_pair := hnd.2.2 (w, s(u, v))
      (List.mem_map.mpr ⟨(w, u₀, v₀), hmem₀, by simp [hsym]⟩)
      (w, s(u, v)) (by simp)
    exact hne_pair rfl
  have hmono : ∀ e₁ e₂, st.rel e₁ e₂ → (apAlgStep G st w u v hu hv).rel e₁ e₂ :=
    fun _ _ h ↦ apAlgStep_rel_mono hu hv h
  have hrel_equiv : Equivalence (apAlgStep G st w u v hu hv).rel := by
    by_cases htri : ({u, v, w} : Finset V) ∈ st.triples
    · simp only [apAlgStep, htri, ↓reduceIte]
      by_cases huv : G.Adj u v
      · simp only [huv, ↓reduceDIte]
        exact mergeRel_equivalence (mergeRel_equivalence hinv.rel_equiv _ _) _ _
      · simp only [huv, ↓reduceDIte]
        exact hinv.rel_equiv
    · simp only [apAlgStep, htri, ↓reduceIte]
      cases hpair : st.pairs s(u, v) with
      | none => exact hinv.rel_equiv
      | some wl =>
        rcases wl with ⟨w', l⟩
        dsimp only
        have heq1 : Equivalence (fun e₁ e₂ ↦
            (e₁, e₂) ∈ (if h' : G.Adj w' u ∧ G.Adj w' v then
              mergeRelSet (mergeRelSet st.relSet (adjEdge G hu.symm) (adjEdge G h'.2.symm))
                (adjEdge G hv.symm) (adjEdge G h'.1.symm)
            else st.relSet)) := by
          split
          · exact mergeRel_equivalence (mergeRel_equivalence hinv.rel_equiv _ _) _ _
          · exact hinv.rel_equiv
        by_cases hl2 : l = 2
        · simp only [hl2, ↓reduceIte]
          exact mergeRel_equivalence heq1 _ _
        · simp only [hl2, ↓reduceIte]
          exact heq1
  have hrel_sound : ∀ e₁ e₂, (apAlgStep G st w u v hu hv).rel e₁ e₂ → APRel G e₁ e₂ := by
    by_cases htri : ({u, v, w} : Finset V) ∈ st.triples
    · simp only [APAlgState.rel, apAlgStep, htri, ↓reduceIte]
      by_cases huv : G.Adj u v
      · simp only [huv, ↓reduceDIte]
        have h3 : IsThreeCycle G u v w := by
          rw [isThreeCycle_def]; exact ⟨huv, hv.symm, hu⟩
        have h1 : APRel G (adjEdge G huv) (adjEdge G hv.symm) := by
          apply APRel.of_tri
          rw [triRel_def]
          exact ⟨u, v, w, h3, Or.inl rfl, Or.inr (Or.inl rfl)⟩
        have h2 : APRel G (adjEdge G hv.symm) (adjEdge G hu.symm) := by
          apply APRel.of_tri
          rw [triRel_def]
          exact ⟨u, v, w, h3, Or.inr (Or.inl rfl),
            Or.inr (Or.inr (by simp [adjEdge, Sym2.eq_swap]))⟩
        have hmid := mergeRel_le_of_equiv ⟨APRel.refl G, APRel.symm, APRel.trans⟩
          hinv.rel_sound h1
        exact mergeRel_le_of_equiv ⟨APRel.refl G, APRel.symm, APRel.trans⟩ hmid h2
      · simp only [huv, ↓reduceDIte]
        exact hinv.rel_sound
    · simp only [APAlgState.rel, apAlgStep, htri, ↓reduceIte]
      cases hpair : st.pairs s(u, v) with
      | none => exact hinv.rel_sound
      | some wl =>
        rcases wl with ⟨w', l⟩
        dsimp only
        have hps := hinv.pairs_sound u v w' l hpair
        have hw'_ne : w' ≠ w := fun h ↦ hnot_proc (h ▸ hps.2.2.2.1)
        have hsound1 : ∀ e₁ e₂,
            (e₁, e₂) ∈ (if h' : G.Adj w' u ∧ G.Adj w' v then
              mergeRelSet (mergeRelSet st.relSet (adjEdge G hu.symm) (adjEdge G h'.2.symm))
                (adjEdge G hv.symm) (adjEdge G h'.1.symm)
            else st.relSet) → APRel G e₁ e₂ := by
          split
          · rename_i h'
            have hc1 : IsFourCycle G u w v w' := by
              rw [isFourCycle_def]; exact ⟨hne, hw'_ne.symm, hu.symm, hv, h'.2.symm, h'.1⟩
            have hc2 : IsFourCycle G v w u w' := by
              rw [isFourCycle_def]; exact ⟨hne.symm, hw'_ne.symm, hv.symm, hu, h'.1.symm, h'.2⟩
            have hp1 : APRel G (adjEdge G hu.symm) (adjEdge G h'.2.symm) := by
              apply APRel.of_par
              rw [parRel_def]
              exact ⟨u, w, v, w', hc1, rfl, rfl⟩
            have hp2 : APRel G (adjEdge G hv.symm) (adjEdge G h'.1.symm) := by
              apply APRel.of_par
              rw [parRel_def]
              exact ⟨v, w, u, w', hc2, rfl, rfl⟩
            have hmid := mergeRel_le_of_equiv ⟨APRel.refl G, APRel.symm, APRel.trans⟩
              hinv.rel_sound hp1
            exact mergeRel_le_of_equiv ⟨APRel.refl G, APRel.symm, APRel.trans⟩ hmid hp2
          · exact hinv.rel_sound
        by_cases hl2 : l = 2
        · simp only [hl2, ↓reduceIte]
          have hge2 : 2 ≤ l := by omega
          rcases hinv.pairs_ge_two u v w' l hpair hge2 with ⟨w₂, hw₂_ne', hu₂, hv₂, hproc₂⟩
          have hw₂_ne : w₂ ≠ w := fun h ↦ hnot_proc (h ▸ hproc₂)
          have hap : APRel G (adjEdge G hu.symm) (adjEdge G hv.symm) :=
            apRel_common_three_neighbors hne hw₂_ne'.symm hw'_ne hw₂_ne
              hps.2.1 hps.2.2.1 hu₂ hv₂ hu hv
          exact mergeRel_le_of_equiv ⟨APRel.refl G, APRel.symm, APRel.trans⟩ hsound1 hap
        · simp only [hl2, ↓reduceIte]
          exact hsound1
  have htri_imp_adj : ({u, v, w} : Finset V) ∈ st.triples → G.Adj u v := by
    intro hmem
    rcases (hinv.triples_iff {u, v, w}).mp hmem with ⟨w₀, u₀, v₀, hdone₀, heq⟩
    have hvalid₀ := hvalid.1 (w₀, u₀, v₀) (List.mem_append_left _ hdone₀)
    have hdiff : w₀ ≠ w ∨ s(u₀, v₀) ≠ s(u, v) := by
      by_cases hw0 : w₀ = w
      · right
        intro hs
        exact hnot_proc ⟨u₀, v₀, hw0 ▸ hdone₀, hs⟩
      · exact Or.inl hw0
    exact finset_triple_eq_imp_adj hvalid₀.1 hvalid₀.2.1 hu hv hne heq.symm hdiff
  have htriples_iff : ∀ t : Finset V, t ∈ (apAlgStep G st w u v hu hv).triples ↔
      ∃ w' u' v', (w', u', v') ∈ done ++ [(w, u, v)] ∧ t = {u', v', w'} := by
    intro t
    have htr : (apAlgStep G st w u v hu hv).triples = insert ({u, v, w} : Finset V) st.triples := by
      by_cases htri : ({u, v, w} : Finset V) ∈ st.triples
      · simp only [apAlgStep, htri, ↓reduceIte]
        exact (Finset.insert_eq_of_mem htri).symm
      · simp only [apAlgStep, htri, ↓reduceIte]
        cases st.pairs s(u, v) <;> rfl
    rw [htr, Finset.mem_insert, hinv.triples_iff]
    constructor
    · rintro (rfl | ⟨w', u', v', hmem', rfl⟩)
      · exact ⟨w, u, v, hmem_new, rfl⟩
      · exact ⟨w', u', v', List.mem_append_left _ hmem', rfl⟩
    · rintro ⟨w', u', v', hmem', rfl⟩
      rw [List.mem_append, List.mem_singleton] at hmem'
      rcases hmem' with h | h
      · exact Or.inr ⟨w', u', v', h, rfl⟩
      · rcases Prod.mk.inj h with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact Or.inl rfl
  have hpairs_ne : ∀ p : Sym2 V, p ≠ s(u, v) →
      (apAlgStep G st w u v hu hv).pairs p = st.pairs p := by
    intro p hpne
    by_cases htri : ({u, v, w} : Finset V) ∈ st.triples
    · simp only [apAlgStep, htri, ↓reduceIte]
    · simp only [apAlgStep, htri, ↓reduceIte]
      cases st.pairs s(u, v) with
      | none => simp only [hpne, ↓reduceIte]
      | some wl => simp only [hpne, ↓reduceIte]
  have hpairs_sound : ∀ a b w' l, (apAlgStep G st w u v hu hv).pairs s(a, b) = some (w', l) →
      a ≠ b ∧ G.Adj w' a ∧ G.Adj w' b ∧ Processed (done ++ [(w, u, v)]) w' s(a, b) ∧ 1 ≤ l := by
    intro a b w' l hpair
    by_cases htri : ({u, v, w} : Finset V) ∈ st.triples
    · simp only [apAlgStep, htri, ↓reduceIte] at hpair
      rcases hinv.pairs_sound a b w' l hpair with ⟨hab, ha, hb, hproc, hl⟩
      exact ⟨hab, ha, hb, processed_append_singleton.mpr (Or.inl hproc), hl⟩
    · simp only [apAlgStep, htri, ↓reduceIte] at hpair
      cases hp : st.pairs s(u, v) with
      | none =>
        rw [hp] at hpair
        dsimp only at hpair
        by_cases hseq : s(a, b) = s(u, v)
        · simp only [hseq, ↓reduceIte] at hpair
          rcases Prod.mk.inj (Option.some.inj hpair) with ⟨rfl, rfl⟩
          rcases Sym2.eq_iff.mp hseq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hne, hu, hv, processed_append_singleton.mpr (Or.inr ⟨rfl, rfl⟩), le_rfl⟩
          · exact ⟨hne.symm, hv, hu,
              processed_append_singleton.mpr (Or.inr ⟨rfl, Sym2.eq_swap⟩), le_rfl⟩
        · simp only [hseq, ↓reduceIte] at hpair
          rcases hinv.pairs_sound a b w' l hpair with ⟨hab, ha, hb, hproc, hl⟩
          exact ⟨hab, ha, hb, processed_append_singleton.mpr (Or.inl hproc), hl⟩
      | some wl₀ =>
        rcases wl₀ with ⟨w₀, l₀⟩
        rw [hp] at hpair
        dsimp only at hpair
        by_cases hseq : s(a, b) = s(u, v)
        · simp only [hseq, ↓reduceIte] at hpair
          rcases Prod.mk.inj (Option.some.inj hpair) with ⟨rfl, rfl⟩
          rw [← hseq] at hp
          rcases hinv.pairs_sound a b w₀ l₀ hp with ⟨hab, ha, hb, hproc, hl⟩
          exact ⟨hab, ha, hb, processed_append_singleton.mpr (Or.inl hproc), by omega⟩
        · simp only [hseq, ↓reduceIte] at hpair
          rcases hinv.pairs_sound a b w' l hpair with ⟨hab, ha, hb, hproc, hl⟩
          exact ⟨hab, ha, hb, processed_append_singleton.mpr (Or.inl hproc), hl⟩
  have hpairs_ge_two : ∀ a b w' l, (apAlgStep G st w u v hu hv).pairs s(a, b) = some (w', l) →
      2 ≤ l → ∃ w₂, w₂ ≠ w' ∧ G.Adj w₂ a ∧ G.Adj w₂ b ∧
        Processed (done ++ [(w, u, v)]) w₂ s(a, b) := by
    intro a b w' l hpair hl2
    by_cases htri : ({u, v, w} : Finset V) ∈ st.triples
    · simp only [apAlgStep, htri, ↓reduceIte] at hpair
      rcases hinv.pairs_ge_two a b w' l hpair hl2 with ⟨w₂, hne2, ha2, hb2, hp2⟩
      exact ⟨w₂, hne2, ha2, hb2, processed_append_singleton.mpr (Or.inl hp2)⟩
    · simp only [apAlgStep, htri, ↓reduceIte] at hpair
      cases hp : st.pairs s(u, v) with
      | none =>
        rw [hp] at hpair
        dsimp only at hpair
        by_cases hseq : s(a, b) = s(u, v)
        · simp only [hseq, ↓reduceIte] at hpair
          rcases Prod.mk.inj (Option.some.inj hpair) with ⟨_, rfl⟩
          omega
        · simp only [hseq, ↓reduceIte] at hpair
          rcases hinv.pairs_ge_two a b w' l hpair hl2 with ⟨w₂, hne2, ha2, hb2, hp2⟩
          exact ⟨w₂, hne2, ha2, hb2, processed_append_singleton.mpr (Or.inl hp2)⟩
      | some wl₀ =>
        rcases wl₀ with ⟨w₀, l₀⟩
        rw [hp] at hpair
        dsimp only at hpair
        by_cases hseq : s(a, b) = s(u, v)
        · simp only [hseq, ↓reduceIte] at hpair
          rcases Prod.mk.inj (Option.some.inj hpair) with ⟨rfl, rfl⟩
          have hps := hinv.pairs_sound u v w₀ l₀ hp
          have hw_ne : w ≠ w₀ := fun h ↦ hnot_proc (h ▸ hps.2.2.2.1)
          rcases Sym2.eq_iff.mp hseq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨w, hw_ne, hu, hv, processed_append_singleton.mpr (Or.inr ⟨rfl, rfl⟩)⟩
          · exact ⟨w, hw_ne, hv, hu, processed_append_singleton.mpr (Or.inr ⟨rfl, Sym2.eq_swap⟩)⟩
        · simp only [hseq, ↓reduceIte] at hpair
          rcases hinv.pairs_ge_two a b w' l hpair hl2 with ⟨w₂, hne2, ha2, hb2, hp2⟩
          exact ⟨w₂, hne2, ha2, hb2, processed_append_singleton.mpr (Or.inl hp2)⟩
  have hpairs_nonadj_some : ∀ a b, ¬G.Adj a b →
      (∃ x, Processed (done ++ [(w, u, v)]) x s(a, b)) →
      ∃ w' l, (apAlgStep G st w u v hu hv).pairs s(a, b) = some (w', l) ∧
        l = ((done ++ [(w, u, v)]).filter (fun t ↦ s(t.2.1, t.2.2) = s(a, b))).length ∧
        (∀ x (hxa : G.Adj x a) (hxb : G.Adj x b) (ha' : G.Adj w' a) (hb' : G.Adj w' b),
          Processed (done ++ [(w, u, v)]) x s(a, b) → x ≠ w' →
          (apAlgStep G st w u v hu hv).rel (adjEdge G hxa.symm) (adjEdge G hb'.symm) ∧
          (apAlgStep G st w u v hu hv).rel (adjEdge G hxb.symm) (adjEdge G ha'.symm)) ∧
        (3 ≤ l → ∀ (ha' : G.Adj w' a) (hb' : G.Adj w' b),
          (apAlgStep G st w u v hu hv).rel (adjEdge G ha'.symm) (adjEdge G hb'.symm)) := by
    intro a b hnab hex
    by_cases hseq : s(a, b) = s(u, v)
    · have hnuv : ¬G.Adj u v := by
        rcases Sym2.eq_iff.mp hseq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnab
        · exact fun h ↦ hnab h.symm
      have hntri : ({u, v, w} : Finset V) ∉ st.triples := fun ht ↦ hnuv (htri_imp_adj ht)
      have hlen_step :
          ((done ++ [(w, u, v)]).filter (fun t ↦ s(t.2.1, t.2.2) = s(a, b))).length =
            (done.filter (fun t ↦ s(t.2.1, t.2.2) = s(a, b))).length + 1 := by
        rw [List.filter_append, List.length_append]
        have htrue : decide (s(u, v) = s(a, b)) = true := decide_eq_true hseq.symm
        simp only [List.filter_cons, htrue, ↓reduceIte, List.filter_nil, List.length_singleton]
      by_cases hprev : ∃ x, Processed done x s(a, b)
      · rcases hinv.pairs_nonadj_some a b hnab hprev with ⟨w', l, hp_old, hl_old, hrel_old, hl3_old⟩
        have hp_uv : st.pairs s(u, v) = some (w', l) := by rw [← hseq]; exact hp_old
        have hps := hinv.pairs_sound u v w' l hp_uv
        have hpair_new : (apAlgStep G st w u v hu hv).pairs s(a, b) = some (w', l + 1) := by
          simp only [apAlgStep, hntri, ↓reduceIte, hp_uv, hseq]
        refine ⟨w', l + 1, hpair_new, by omega, ?_, ?_⟩
        · intro x hxa hxb ha' hb' hproc hxne
          rcases processed_append_singleton.mp hproc with hpd | ⟨hxw, _⟩
          · rcases hrel_old x hxa hxb ha' hb' hpd hxne with ⟨h1, h2⟩
            exact ⟨hmono _ _ h1, hmono _ _ h2⟩
          · subst x
            have h' : G.Adj w' u ∧ G.Adj w' v := ⟨hps.2.1, hps.2.2.1⟩
            let R1 := mergeRel (mergeRel st.rel (adjEdge G hu.symm) (adjEdge G h'.2.symm))
              (adjEdge G hv.symm) (adjEdge G h'.1.symm)
            have hstep1 : R1 (adjEdge G hu.symm) (adjEdge G h'.2.symm) :=
              mergeRel_mono (mergeRel_pair hinv.rel_equiv _ _)
            have hstep2 : R1 (adjEdge G hv.symm) (adjEdge G h'.1.symm) :=
              mergeRel_pair (mergeRel_equivalence hinv.rel_equiv _ _) _ _
            have hd : (if h'' : G.Adj w' u ∧ G.Adj w' v then
                mergeRelSet (mergeRelSet st.relSet (adjEdge G hu.symm) (adjEdge G h''.2.symm))
                  (adjEdge G hv.symm) (adjEdge G h''.1.symm)
              else st.relSet) =
                mergeRelSet (mergeRelSet st.relSet (adjEdge G hu.symm) (adjEdge G h'.2.symm))
                  (adjEdge G hv.symm) (adjEdge G h'.1.symm) := by
              split
              · rfl
              · contradiction
            have hboth :
                (apAlgStep G st w u v hu hv).rel (adjEdge G hu.symm) (adjEdge G h'.2.symm) ∧
                (apAlgStep G st w u v hu hv).rel (adjEdge G hv.symm) (adjEdge G h'.1.symm) := by
              simp only [APAlgState.rel, apAlgStep, hntri, ↓reduceIte, hp_uv, hd]
              by_cases hl2 : l = 2
              · simp only [hl2, ↓reduceIte]
                exact ⟨mergeRel_mono hstep1, mergeRel_mono hstep2⟩
              · simp only [hl2, ↓reduceIte]
                exact ⟨hstep1, hstep2⟩
            rcases Sym2.eq_iff.mp hseq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hboth
            · exact ⟨hboth.2, hboth.1⟩
        · intro hl3 ha' hb'
          by_cases hl2 : l = 2
          · have h' : G.Adj w' u ∧ G.Adj w' v := ⟨hps.2.1, hps.2.2.1⟩
            let R1 := mergeRel (mergeRel st.rel (adjEdge G hu.symm) (adjEdge G h'.2.symm))
              (adjEdge G hv.symm) (adjEdge G h'.1.symm)
            have hR1 : Equivalence R1 :=
              mergeRel_equivalence (mergeRel_equivalence hinv.rel_equiv _ _) _ _
            have hR2 : Equivalence (mergeRel R1 (adjEdge G hu.symm) (adjEdge G hv.symm)) :=
              mergeRel_equivalence hR1 _ _
            have h1 : R1 (adjEdge G hu.symm) (adjEdge G h'.2.symm) :=
              mergeRel_mono (mergeRel_pair hinv.rel_equiv _ _)
            have h2 : R1 (adjEdge G hv.symm) (adjEdge G h'.1.symm) :=
              mergeRel_pair (mergeRel_equivalence hinv.rel_equiv _ _) _ _
            have h3 : mergeRel R1 (adjEdge G hu.symm) (adjEdge G hv.symm)
                (adjEdge G hu.symm) (adjEdge G hv.symm) :=
              mergeRel_pair hR1 _ _
            have huv' : mergeRel R1 (adjEdge G hu.symm) (adjEdge G hv.symm)
                (adjEdge G h'.1.symm) (adjEdge G h'.2.symm) :=
              hR2.trans (hR2.symm (mergeRel_mono h2))
                (hR2.trans (hR2.symm h3) (mergeRel_mono h1))
            have hd : (if h'' : G.Adj w' u ∧ G.Adj w' v then
                mergeRelSet (mergeRelSet st.relSet (adjEdge G hu.symm) (adjEdge G h''.2.symm))
                  (adjEdge G hv.symm) (adjEdge G h''.1.symm)
              else st.relSet) =
                mergeRelSet (mergeRelSet st.relSet (adjEdge G hu.symm) (adjEdge G h'.2.symm))
                  (adjEdge G hv.symm) (adjEdge G h'.1.symm) := by
              split
              · rfl
              · contradiction
            have hstep_rel : (apAlgStep G st w u v hu hv).rel =
                mergeRel R1 (adjEdge G hu.symm) (adjEdge G hv.symm) := by
              simp only [apAlgStep, hntri, ↓reduceIte, hp_uv, hl2]
              rw [hd]
              rfl
            rw [hstep_rel]
            rcases Sym2.eq_iff.mp hseq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact huv'
            · exact hR2.symm huv'
          · have hl_ge3 : 3 ≤ l := by omega
            exact hmono _ _ (hl3_old hl_ge3 ha' hb')
      · have hp_none : st.pairs s(a, b) = none := hinv.pairs_nonadj_none a b hnab hprev
        have hp_uv : st.pairs s(u, v) = none := by rw [← hseq]; exact hp_none
        have hlen_zero : (done.filter (fun t ↦ s(t.2.1, t.2.2) = s(a, b))).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro t ht heq
          apply hprev
          exact ⟨t.1, t.2.1, t.2.2, ht, of_decide_eq_true heq⟩
        have hpair_new : (apAlgStep G st w u v hu hv).pairs s(a, b) = some (w, 1) := by
          simp only [apAlgStep, hntri, ↓reduceIte, hp_uv, hseq]
        refine ⟨w, 1, hpair_new, by omega, ?_, ?_⟩
        · intro x _ _ _ _ hproc hxne
          rcases processed_append_singleton.mp hproc with hpd | ⟨rfl, _⟩
          · exact (hprev ⟨x, hpd⟩).elim
          · exact (hxne rfl).elim
        · intro h3
          omega
    · have hex_old : ∃ x, Processed done x s(a, b) := by
        rcases hex with ⟨x, hx⟩
        rcases processed_append_singleton.mp hx with hpd | ⟨_, hse⟩
        · exact ⟨x, hpd⟩
        · exact (hseq hse).elim
      rcases hinv.pairs_nonadj_some a b hnab hex_old with ⟨w', l, hp_old, hl_old, hrel_old, hl3_old⟩
      have hpair_eq := hpairs_ne s(a, b) hseq
      have hlen_eq :
          ((done ++ [(w, u, v)]).filter (fun t ↦ s(t.2.1, t.2.2) = s(a, b))).length =
            (done.filter (fun t ↦ s(t.2.1, t.2.2) = s(a, b))).length := by
        rw [List.filter_append, List.length_append]
        have hfalse : decide (s(u, v) = s(a, b)) = false := decide_eq_false (Ne.symm hseq)
        simp only [List.filter_cons, hfalse, Bool.false_eq_true, ↓reduceIte, List.filter_nil,
          List.length_nil, add_zero]
      refine ⟨w', l, by rw [hpair_eq, hp_old], by rw [hlen_eq, hl_old], ?_, ?_⟩
      · intro x hxa hxb ha' hb' hproc hxne
        rcases processed_append_singleton.mp hproc with hpd | ⟨_, hse⟩
        · rcases hrel_old x hxa hxb ha' hb' hpd hxne with ⟨h1, h2⟩
          exact ⟨hmono _ _ h1, hmono _ _ h2⟩
        · exact (hseq hse).elim
      · intro hl3 ha' hb'
        exact hmono _ _ (hl3_old hl3 ha' hb')
  have hpairs_nonadj_none : ∀ a b, ¬G.Adj a b →
      (¬∃ x, Processed (done ++ [(w, u, v)]) x s(a, b)) →
      (apAlgStep G st w u v hu hv).pairs s(a, b) = none := by
    intro a b hnab hno
    have hseq : s(a, b) ≠ s(u, v) := by
      intro heq
      apply hno
      exact ⟨w, processed_append_singleton.mpr (Or.inr ⟨rfl, heq⟩)⟩
    have hno_old : ¬∃ x, Processed done x s(a, b) := by
      rintro ⟨x, hx⟩
      exact hno ⟨x, processed_append_singleton.mpr (Or.inl hx)⟩
    rw [hpairs_ne s(a, b) hseq, hinv.pairs_nonadj_none a b hnab hno_old]
  have htri_now : ∀ a b c (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a),
      ({u, v, w} : Finset V) ∈ st.triples → ({u, v, w} : Finset V) = {a, b, c} →
      (apAlgStep G st w u v hu hv).rel (adjEdge G hab) (adjEdge G hbc) ∧
      (apAlgStep G st w u v hu hv).rel (adjEdge G hbc) (adjEdge G hca) := by
    intro a b c hab hbc hca htri_mem heq_set
    have huv : G.Adj u v := htri_imp_adj htri_mem
    have hrel_step : (apAlgStep G st w u v hu hv).rel =
        mergeRel (mergeRel st.rel (adjEdge G huv) (adjEdge G hv.symm))
          (adjEdge G hv.symm) (adjEdge G hu.symm) := by
      simp only [apAlgStep, htri_mem, ↓reduceIte, huv, ↓reduceDIte]
      rfl
    have h_uv_vw : (apAlgStep G st w u v hu hv).rel (adjEdge G huv) (adjEdge G hv.symm) := by
      rw [hrel_step]
      exact mergeRel_mono (mergeRel_pair hinv.rel_equiv _ _)
    have h_vw_uw : (apAlgStep G st w u v hu hv).rel (adjEdge G hv.symm) (adjEdge G hu.symm) := by
      rw [hrel_step]
      exact mergeRel_pair (mergeRel_equivalence hinv.rel_equiv _ _) _ _
    have hall_edge : ∀ (x y : V) (hxy : G.Adj x y),
        x ∈ ({u, v, w} : Finset V) → y ∈ ({u, v, w} : Finset V) →
        (apAlgStep G st w u v hu hv).rel (adjEdge G hxy) (adjEdge G hv.symm) := by
      intro x y hxy hx hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (G.ne_of_adj hxy rfl).elim
      · exact h_uv_vw
      · exact hrel_equiv.symm h_vw_uw
      · rw [← adjEdge_symm G hxy]; exact h_uv_vw
      · exact (G.ne_of_adj hxy rfl).elim
      · exact hrel_equiv.refl _
      · rw [← adjEdge_symm G hxy]; exact hrel_equiv.symm h_vw_uw
      · rw [← adjEdge_symm G hxy]; exact hrel_equiv.refl _
      · exact (G.ne_of_adj hxy rfl).elim
    have ha_mem : a ∈ ({u, v, w} : Finset V) := by rw [heq_set]; simp
    have hb_mem : b ∈ ({u, v, w} : Finset V) := by rw [heq_set]; simp
    have hc_mem : c ∈ ({u, v, w} : Finset V) := by rw [heq_set]; simp
    have h1 := hall_edge a b hab ha_mem hb_mem
    have h2 := hall_edge b c hbc hb_mem hc_mem
    have h3 := hall_edge c a hca hc_mem ha_mem
    exact ⟨hrel_equiv.trans h1 (hrel_equiv.symm h2), hrel_equiv.trans h2 (hrel_equiv.symm h3)⟩
  have htri_merged : ∀ a b c (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a),
      (∃ t₁ t₂ : V × V × V, t₁ ∈ done ++ [(w, u, v)] ∧ t₂ ∈ done ++ [(w, u, v)] ∧ t₁.1 ≠ t₂.1 ∧
        ({t₁.2.1, t₁.2.2, t₁.1} : Finset V) = {a, b, c} ∧
        ({t₂.2.1, t₂.2.2, t₂.1} : Finset V) = {a, b, c}) →
      (apAlgStep G st w u v hu hv).rel (adjEdge G hab) (adjEdge G hbc) ∧
      (apAlgStep G st w u v hu hv).rel (adjEdge G hbc) (adjEdge G hca) := by
    intro a b c hab hbc hca ⟨t₁, t₂, ht₁, ht₂, hne12, heq1, heq2⟩
    rw [List.mem_append, List.mem_singleton] at ht₁ ht₂
    rcases ht₁ with ht₁ | rfl <;> rcases ht₂ with ht₂ | rfl
    · rcases hinv.tri_merged a b c hab hbc hca ⟨t₁, t₂, ht₁, ht₂, hne12, heq1, heq2⟩ with ⟨h1, h2⟩
      exact ⟨hmono _ _ h1, hmono _ _ h2⟩
    · have htri_mem : ({u, v, w} : Finset V) ∈ st.triples := by
        rw [hinv.triples_iff]
        exact ⟨t₁.1, t₁.2.1, t₁.2.2, ht₁, heq2.trans heq1.symm⟩
      exact htri_now a b c hab hbc hca htri_mem heq2
    · have htri_mem : ({u, v, w} : Finset V) ∈ st.triples := by
        rw [hinv.triples_iff]
        exact ⟨t₂.1, t₂.2.1, t₂.2.2, ht₂, heq1.trans heq2.symm⟩
      exact htri_now a b c hab hbc hca htri_mem heq1
    · exact (hne12 rfl).elim
  exact ⟨hrel_equiv, hrel_sound, htriples_iff, hpairs_sound, hpairs_ge_two,
    hpairs_nonadj_some, hpairs_nonadj_none, htri_merged⟩

private theorem apAlgInv_runList {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
    (rem : List (V × V × V)) :
    ∀ (done : List (V × V × V)) (st : APAlgState G),
      APAlgInv G done st →
      ValidSchedule G (done ++ rem) →
      APAlgInv G (done ++ rem) (apAlgRunList G rem st) := by
  induction rem with
  | nil =>
    intro done st hinv _
    simpa [apAlgRunList] using hinv
  | cons t rest ih =>
    intro done st hinv hvalid
    have hvalid_prefix : ValidSchedule G (done ++ [t]) := by
      constructor
      · intro x hx
        apply hvalid.1
        rw [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact List.mem_append_left _ hx
        · exact List.mem_append_right _ List.mem_cons_self
      · have hsub : List.Sublist ((done ++ [t]).map (fun x ↦ (x.1, s(x.2.1, x.2.2))))
            ((done ++ t :: rest).map (fun x ↦ (x.1, s(x.2.1, x.2.2)))) := by
          apply List.Sublist.map
          exact List.Sublist.append_left (List.Sublist.cons_cons t (List.nil_sublist rest)) done
        exact hvalid.2.sublist hsub
    have hinv' := apAlgInv_step hinv hvalid_prefix
    have hassoc : (done ++ [t]) ++ rest = done ++ t :: rest := by simp
    rw [← hassoc] at hvalid ⊢
    exact ih (done ++ [t]) (apAlgStepRaw G st t) hinv' hvalid

private theorem apAlgRunListEarly_eq_or_single {G : SimpleGraph V}
    [DecidableEq V] [DecidableRel G.Adj] (rem : List (V × V × V)) :
    ∀ (done : List (V × V × V)) (st : APAlgState G),
      APAlgInv G done st →
      ValidSchedule G (done ++ rem) →
      apAlgRunListEarly G rem st = apAlgRunList G rem st ∨
        (IsSingleClass G (apAlgRunListEarly G rem st).rel ∧
          ∀ e₁ e₂, (apAlgRunListEarly G rem st).rel e₁ e₂ → APRel G e₁ e₂) := by
  induction rem with
  | nil =>
    intro _ _ _ _
    exact Or.inl rfl
  | cons t rest ih =>
    intro done st hinv hvalid
    have hvalid_prefix : ValidSchedule G (done ++ [t]) := by
      constructor
      · intro x hx
        apply hvalid.1
        rw [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact List.mem_append_left _ hx
        · exact List.mem_append_right _ List.mem_cons_self
      · have hsub : List.Sublist ((done ++ [t]).map (fun x ↦ (x.1, s(x.2.1, x.2.2))))
            ((done ++ t :: rest).map (fun x ↦ (x.1, s(x.2.1, x.2.2)))) := by
          apply List.Sublist.map
          exact List.Sublist.append_left (List.Sublist.cons_cons t (List.nil_sublist rest)) done
        exact hvalid.2.sublist hsub
    have hinv' := apAlgInv_step hinv hvalid_prefix
    simp only [apAlgRunListEarly, apAlgRunList, List.foldl_cons]
    by_cases hsc : IsSingleClass G (apAlgStepRaw G st t).rel
    · right
      split
      · exact ⟨hsc, hinv'.rel_sound⟩
      · contradiction
    · split
      · contradiction
      · have hassoc : (done ++ [t]) ++ rest = done ++ t :: rest := by simp
        rw [← hassoc] at hvalid
        exact ih (done ++ [t]) (apAlgStepRaw G st t) hinv' hvalid

private theorem apAlg_final_inv {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
    {vs : List V} (hvs_nodup : vs.Nodup) {adj : V → List V}
    (hadj_nodup : ∀ w, (adj w).Nodup) (hadj_mem : ∀ w x, x ∈ adj w ↔ G.Adj w x) :
    APAlgInv G (apAlgSchedule vs adj) (apAlgRun G vs adj) := by
  have hvalid := validSchedule_apAlgSchedule hvs_nodup hadj_nodup hadj_mem
  have h := apAlgInv_runList (apAlgSchedule vs adj) [] (apAlgInit G) (apAlgInv_init G) (by simpa)
  simpa [apAlgRun] using h

/-- **Correctness without early stopping**: for any finite simple graph `G` given by a complete
`Nodup` vertex list `vs` and `Nodup` adjacency lists `adj`, `apAlgRun` computes the exact
angle-preserving equivalence relation `APRel G`. -/
theorem apAlg_correct {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
    {vs : List V} (hvs_nodup : vs.Nodup) (hvs_mem : ∀ w, w ∈ vs)
    {adj : V → List V} (hadj_nodup : ∀ w, (adj w).Nodup)
    (hadj_mem : ∀ w x, x ∈ adj w ↔ G.Adj w x) :
    ∀ e₁ e₂ : G.edgeSet, (apAlgRun G vs adj).rel e₁ e₂ ↔ APRel G e₁ e₂ := by
  have hinv := apAlg_final_inv hvs_nodup hadj_nodup hadj_mem
  have hproc_all : ∀ {w u v : V}, G.Adj w u → G.Adj w v → u ≠ v →
      Processed (apAlgSchedule vs adj) w s(u, v) := by
    intro w u v hu hv hne
    rcases complete_apAlgSchedule hvs_mem hadj_mem hu hv hne with h | h
    · exact ⟨u, v, h, rfl⟩
    · exact ⟨v, u, h, Sym2.eq_swap⟩
  have htri_comp : ∀ e₁ e₂ : G.edgeSet, TriRel G e₁ e₂ → (apAlgRun G vs adj).rel e₁ e₂ := by
    intro e₁ e₂ htri
    rw [triRel_def] at htri
    rcases htri with ⟨a, b, c, h3, h1, h2⟩
    rw [isThreeCycle_def] at h3
    rcases h3 with ⟨hab, hbc, hca⟩
    have hpa := complete_apAlgSchedule hvs_mem hadj_mem hab hca.symm (G.ne_of_adj hbc)
    have hpb := complete_apAlgSchedule hvs_mem hadj_mem hab.symm hbc (G.ne_of_adj hca).symm
    have hex_t1 : ∃ t₁ ∈ apAlgSchedule vs adj,
        t₁.1 = a ∧ ({t₁.2.1, t₁.2.2, t₁.1} : Finset V) = {a, b, c} := by
      rcases hpa with h | h
      · exact ⟨(a, b, c), h, rfl, by ext x; simp [or_comm, or_left_comm]⟩
      · exact ⟨(a, c, b), h, rfl, by ext x; simp [or_comm, or_left_comm]⟩
    have hex_t2 : ∃ t₂ ∈ apAlgSchedule vs adj,
        t₂.1 = b ∧ ({t₂.2.1, t₂.2.2, t₂.1} : Finset V) = {a, b, c} := by
      rcases hpb with h | h
      · exact ⟨(b, a, c), h, rfl, by ext x; simp [or_comm]⟩
      · exact ⟨(b, c, a), h, rfl, by ext x; simp [or_comm, or_left_comm]⟩
    rcases hex_t1 with ⟨t₁, ht₁, h1a, heq1⟩
    rcases hex_t2 with ⟨t₂, ht₂, h2b, heq2⟩
    have hm := hinv.tri_merged a b c hab hbc hca
      ⟨t₁, t₂, ht₁, ht₂, by rw [h1a, h2b]; exact G.ne_of_adj hab, heq1, heq2⟩
    have hto_bc : ∀ e : G.edgeSet,
        (e.1 = s(a, b) ∨ e.1 = s(b, c) ∨ e.1 = s(c, a)) →
        (apAlgRun G vs adj).rel e (adjEdge G hbc) := by
      intro e he
      rcases he with he | he | he
      · have : e = adjEdge G hab := Subtype.ext he
        rw [this]; exact hm.1
      · have : e = adjEdge G hbc := Subtype.ext he
        rw [this]; exact hinv.rel_equiv.refl _
      · have : e = adjEdge G hca := Subtype.ext he
        rw [this]; exact hinv.rel_equiv.symm hm.2
    exact hinv.rel_equiv.trans (hto_bc e₁ h1) (hinv.rel_equiv.symm (hto_bc e₂ h2))
  have hpar_comp : ∀ e₁ e₂ : G.edgeSet, ParRel G e₁ e₂ → (apAlgRun G vs adj).rel e₁ e₂ := by
    intro e₁ e₂ hpar
    rw [parRel_def] at hpar
    rcases hpar with ⟨u, w₁, v, w₂, h4, he1, he2⟩
    rw [isFourCycle_def] at h4
    rcases h4 with ⟨huv, hw12, hu1, hv1, hv2, hu2⟩
    have he1' : e₁ = adjEdge G hu1 := Subtype.ext he1
    have he2' : e₂ = adjEdge G hv2 := Subtype.ext he2
    rw [he1', he2']
    by_cases hadj_uv : G.Adj u v
    · have ht1 : TriRel G (adjEdge G hu1) (adjEdge G hadj_uv) := by
        rw [triRel_def]
        refine ⟨u, w₁, v, ?_, Or.inl rfl, Or.inr (Or.inr (by simp [adjEdge, Sym2.eq_swap]))⟩
        rw [isThreeCycle_def]; exact ⟨hu1, hv1, hadj_uv.symm⟩
      have ht2 : TriRel G (adjEdge G hadj_uv) (adjEdge G hv2) := by
        rw [triRel_def]
        refine ⟨u, v, w₂, ?_, Or.inl rfl, Or.inr (Or.inl rfl)⟩
        rw [isThreeCycle_def]; exact ⟨hadj_uv, hv2, hu2⟩
      exact hinv.rel_equiv.trans (htri_comp _ _ ht1) (htri_comp _ _ ht2)
    · have hp1 : Processed (apAlgSchedule vs adj) w₁ s(u, v) := hproc_all hu1.symm hv1 huv
      have hp2 : Processed (apAlgSchedule vs adj) w₂ s(u, v) := hproc_all hu2 hv2.symm huv
      rcases hinv.pairs_nonadj_some u v hadj_uv ⟨w₁, hp1⟩ with
        ⟨w', l, hpair, hl_len, hrel_w', hl3_w'⟩
      have hps := hinv.pairs_sound u v w' l hpair
      have hu' : G.Adj w' u := hps.2.1
      have hv' : G.Adj w' v := hps.2.2.1
      by_cases hw1 : w₁ = w'
      · subst hw1
        have hrel2 := (hrel_w' w₂ hu2 hv2.symm hu' hv' hp2 hw12.symm).2
        exact hinv.rel_equiv.symm hrel2
      · by_cases hw2 : w₂ = w'
        · subst hw2
          exact (hrel_w' w₁ hu1.symm hv1 hu' hv' hp1 hw1).1
        · have hrel1 := (hrel_w' w₁ hu1.symm hv1 hu' hv' hp1 hw1).1
          have hrel2 := (hrel_w' w₂ hu2 hv2.symm hu' hv' hp2 hw2).2
          have hmem_filt : ∀ x, Processed (apAlgSchedule vs adj) x s(u, v) →
              x ∈ ((apAlgSchedule vs adj).filter
                (fun t ↦ s(t.2.1, t.2.2) = s(u, v))).map Prod.fst := by
            intro x ⟨a, b, hmem, hsym⟩
            rw [List.mem_map]
            exact ⟨(x, a, b), List.mem_filter.mpr ⟨hmem, decide_eq_true hsym⟩, rfl⟩
          set fl := (apAlgSchedule vs adj).filter (fun t ↦ s(t.2.1, t.2.2) = s(u, v))
          have hsub3 : ({w₁, w₂, w'} : Finset V) ⊆ (fl.map Prod.fst).toFinset := by
            intro x hx
            rw [List.mem_toFinset]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact hmem_filt x hp1
            · exact hmem_filt x hp2
            · exact hmem_filt x hps.2.2.2.1
          have hcard3 : 3 ≤ fl.length := by
            have hc1 : ({w₁, w₂, w'} : Finset V).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_pair hw2]
              simp [hw12, hw1]
            have hc2 : ({w₁, w₂, w'} : Finset V).card ≤ (fl.map Prod.fst).toFinset.card :=
              Finset.card_le_card hsub3
            have hc3 : (fl.map Prod.fst).toFinset.card ≤ (fl.map Prod.fst).length :=
              List.toFinset_card_le _
            rw [List.length_map] at hc3
            omega
          have hl3 : 3 ≤ l := by rw [hl_len]; exact hcard3
          have hself := hl3_w' hl3 hu' hv'
          exact hinv.rel_equiv.trans hrel1
            (hinv.rel_equiv.trans (hinv.rel_equiv.symm hself) (hinv.rel_equiv.symm hrel2))
  intro e₁ e₂
  exact ⟨hinv.rel_sound e₁ e₂, APRel.le_of_equiv hinv.rel_equiv htri_comp hpar_comp⟩

/-- **Correctness with early stopping**: halting as soon as $E$ has a single
equivalence class still returns the exact relation `APRel G`. -/
theorem apAlgEarly_correct {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
    {vs : List V} (hvs_nodup : vs.Nodup) (hvs_mem : ∀ w, w ∈ vs)
    {adj : V → List V} (hadj_nodup : ∀ w, (adj w).Nodup)
    (hadj_mem : ∀ w x, x ∈ adj w ↔ G.Adj w x) :
    ∀ e₁ e₂ : G.edgeSet, (apAlgRunEarly G vs adj).rel e₁ e₂ ↔ APRel G e₁ e₂ := by
  have hvalid := validSchedule_apAlgSchedule hvs_nodup hadj_nodup hadj_mem
  rcases apAlgRunListEarly_eq_or_single (apAlgSchedule vs adj) [] (apAlgInit G)
      (apAlgInv_init G) (by simpa) with heq | ⟨hsc, hsound⟩
  · intro e₁ e₂
    simp only [apAlgRunEarly, heq]
    exact apAlg_correct hvs_nodup hvs_mem hadj_nodup hadj_mem e₁ e₂
  · intro e₁ e₂
    have h1 : (apAlgRunEarly G vs adj).rel e₁ e₂ := hsc e₁ e₂
    exact ⟨hsound e₁ e₂, fun _ ↦ h1⟩

/-- **Induced $K_{2,s}$ detection**: running `apAlgRun` without early stopping
and checking `¬G.Adj u v` for entries `{u, v} ↦ (w', l)` in `S` with `3 ≤ l` detects precisely
those pairs of distinct non-adjacent vertices having at least 3 common neighbors. -/
theorem apAlg_detects_K2s [Fintype V] {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
    {vs : List V} (hvs_nodup : vs.Nodup) (hvs_mem : ∀ w, w ∈ vs)
    {adj : V → List V} (hadj_nodup : ∀ w, (adj w).Nodup)
    (hadj_mem : ∀ w x, x ∈ adj w ↔ G.Adj w x)
    (u v : V) :
    (¬G.Adj u v ∧ ∃ w' l, (apAlgRun G vs adj).pairs s(u, v) = some (w', l) ∧ 3 ≤ l) ↔
      u ≠ v ∧ ¬G.Adj u v ∧ 3 ≤ (G.neighborFinset u ∩ G.neighborFinset v).card := by
  have hinv := apAlg_final_inv hvs_nodup hadj_nodup hadj_mem
  have hvalid := validSchedule_apAlgSchedule hvs_nodup hadj_nodup hadj_mem
  set fl := (apAlgSchedule vs adj).filter (fun t ↦ s(t.2.1, t.2.2) = s(u, v))
  have hfl_nodup : (fl.map Prod.fst).Nodup := by
    have hnd_sub : (fl.map (fun t ↦ (t.1, s(t.2.1, t.2.2)))).Nodup :=
      hvalid.2.sublist (List.Sublist.map _ (List.filter_sublist))
    have hconst : ∀ t ∈ fl, s(t.2.1, t.2.2) = s(u, v) := fun t ht ↦
      of_decide_eq_true (List.mem_filter.mp ht).2
    have hmap_eq : fl.map (fun t ↦ (t.1, s(t.2.1, t.2.2))) =
        (fl.map Prod.fst).map (fun x ↦ (x, s(u, v))) := by
      rw [List.map_map]
      exact List.map_congr_left (fun t ht ↦ by simp [hconst t ht])
    rw [hmap_eq] at hnd_sub
    exact List.Nodup.of_map _ hnd_sub
  have hfl_card_eq : ∀ (huv : u ≠ v),
      fl.length = (G.neighborFinset u ∩ G.neighborFinset v).card := by
    intro huv
    have hset : (fl.map Prod.fst).toFinset = G.neighborFinset u ∩ G.neighborFinset v := by
      ext x
      simp only [List.mem_toFinset, List.mem_map, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨t, ht, rfl⟩
        have ht_mem := (List.mem_filter.mp ht).1
        have ht_sym : s(t.2.1, t.2.2) = s(u, v) := of_decide_eq_true (List.mem_filter.mp ht).2
        rcases hvalid.1 t ht_mem with ⟨ha1, ha2, _⟩
        rcases Sym2.eq_iff.mp ht_sym with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1] at ha1; rw [h2] at ha2; exact ⟨ha1.symm, ha2.symm⟩
        · rw [h1] at ha1; rw [h2] at ha2; exact ⟨ha2.symm, ha1.symm⟩
      · rintro ⟨hxu, hxv⟩
        rcases complete_apAlgSchedule hvs_mem hadj_mem hxu.symm hxv.symm huv with h | h
        · exact ⟨(x, u, v), List.mem_filter.mpr ⟨h, by simp⟩, rfl⟩
        · exact ⟨(x, v, u), List.mem_filter.mpr ⟨h, by simp [Sym2.eq_swap]⟩, rfl⟩
    rw [← hset, List.toFinset_card_of_nodup hfl_nodup, List.length_map]
  constructor
  · rintro ⟨hnab, w', l, hpair, hl3⟩
    have hps := hinv.pairs_sound u v w' l hpair
    rcases hinv.pairs_nonadj_some u v hnab ⟨w', hps.2.2.2.1⟩ with
      ⟨w'', l', hpair', hl_len, _, _⟩
    rw [hpair] at hpair'
    rcases Prod.mk.inj (Option.some.inj hpair') with ⟨_, rfl⟩
    refine ⟨hps.1, hnab, ?_⟩
    rw [← hfl_card_eq hps.1, ← hl_len]
    exact hl3
  · rintro ⟨huv, hnab, hcard3⟩
    have hne_inter : (G.neighborFinset u ∩ G.neighborFinset v).Nonempty :=
      Finset.card_pos.mp (by omega)
    rcases hne_inter with ⟨w₀, hw₀⟩
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw₀
    have hproc : Processed (apAlgSchedule vs adj) w₀ s(u, v) := by
      rcases complete_apAlgSchedule hvs_mem hadj_mem hw₀.1.symm hw₀.2.symm huv with h | h
      · exact ⟨u, v, h, rfl⟩
      · exact ⟨v, u, h, Sym2.eq_swap⟩
    rcases hinv.pairs_nonadj_some u v hnab ⟨w₀, hproc⟩ with ⟨w', l, hpair, hl_len, _, _⟩
    refine ⟨hnab, w', l, hpair, ?_⟩
    rw [hl_len, hfl_card_eq huv]
    exact hcard3

end Correctness

/-! ### Iteration Bound and Complexity (Subsection 1.1) -/

section Complexity

variable {V : Type*}

/-- The exact number of inner-loop iterations executed by `apAlgRun` (without early stopping)
equals $\sum_{w \in V_G} \binom{\deg w}{2}$. -/
theorem apAlg_step_count [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {vs : List V} (hvs_nodup : vs.Nodup) (hvs_mem : ∀ w, w ∈ vs)
    {adj : V → List V} (hadj_nodup : ∀ w, (adj w).Nodup)
    (hadj_mem : ∀ w x, x ∈ adj w ↔ G.Adj w x) :
    (apAlgSchedule vs adj).length = ∑ w : V, (G.degree w).choose 2 := by
  classical
  have hdeg : ∀ w : V, (adj w).length = G.degree w := by
    intro w
    have hset : (adj w).toFinset = G.neighborFinset w := by
      ext x
      simp only [List.mem_toFinset, SimpleGraph.mem_neighborFinset]
      exact hadj_mem w x
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hset,
      List.toFinset_card_of_nodup (hadj_nodup w)]
  simp only [apAlgSchedule, List.length_flatMap, List.length_map, unorderedPairs_length, hdeg]
  have hvs_fin : vs.toFinset = Finset.univ := by
    ext w
    simp [hvs_mem]
  rw [← hvs_fin, ← List.sum_toFinset _ hvs_nodup]

/-- **Iteration bound**: for every finite simple graph $G$ with maximum degree
$d = \Delta(G)$ and $m = |E_G|$ edges,
$$
  \sum_{w \in V_G} \binom{\deg w}{2} \le (d - 1) m.
$$
This holds unconditionally in `ℕ` (including when $d = 0$, where both sides vanish). -/
theorem apAlg_iteration_bound [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ w : V, (G.degree w).choose 2 ≤ (G.maxDegree - 1) * G.edgeFinset.card := by
  have htwo_choose : ∀ n : ℕ, 2 * n.choose 2 = n * (n - 1) := by
    intro n
    rw [Nat.choose_two_right]
    have heven : 2 ∣ n * (n - 1) := by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k - 1), by ring⟩
      · refine ⟨(2 * k + 1) * k, ?_⟩
        rw [Nat.add_sub_cancel]
        ring
    exact Nat.mul_div_cancel' heven
  have hdouble :
      2 * ∑ w : V, (G.degree w).choose 2 ≤ 2 * ((G.maxDegree - 1) * G.edgeFinset.card) := by
    rw [Finset.mul_sum]
    calc
      ∑ w : V, 2 * (G.degree w).choose 2
          = ∑ w : V, G.degree w * (G.degree w - 1) := by
            refine Finset.sum_congr rfl (fun w _ ↦ htwo_choose (G.degree w))
      _ ≤ ∑ w : V, G.degree w * (G.maxDegree - 1) := by
            refine Finset.sum_le_sum (fun w _ ↦ ?_)
            exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (G.degree_le_maxDegree w) 1)
      _ = (∑ w : V, G.degree w) * (G.maxDegree - 1) := by
            rw [Finset.sum_mul]
      _ = (2 * G.edgeFinset.card) * (G.maxDegree - 1) := by
            rw [G.sum_degrees_eq_twice_card_edges]
      _ = 2 * ((G.maxDegree - 1) * G.edgeFinset.card) := by
            ring
  exact Nat.le_of_mul_le_mul_left hdouble (by decide : 0 < 2)

/-- Combined upper bound on the total number of inner-loop iterations of `apAlgRun`. -/
theorem apAlg_step_count_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {vs : List V} (hvs_nodup : vs.Nodup) (hvs_mem : ∀ w, w ∈ vs)
    {adj : V → List V} (hadj_nodup : ∀ w, (adj w).Nodup)
    (hadj_mem : ∀ w x, x ∈ adj w ↔ G.Adj w x) :
    (apAlgSchedule vs adj).length ≤ (G.maxDegree - 1) * G.edgeFinset.card := by
  rw [apAlg_step_count hvs_nodup hvs_mem hadj_nodup hadj_mem]
  exact apAlg_iteration_bound G

end Complexity

end Papers.arxiv_2305_01570
