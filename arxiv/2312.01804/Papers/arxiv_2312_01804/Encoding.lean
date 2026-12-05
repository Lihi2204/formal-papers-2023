module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Chiarelli, Clément Dallard, Andreas
   Darmann, Stefan Lendl, Martin Milanič, Peter Muršič, Ulrich Pferschy, "Minimizing Maximum
   Dissatisfaction in the Allocation of Indivisible Items under a Common Preference Graph",
   arXiv:2312.01804, https://arxiv.org/abs/2312.01804. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Parameterized
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Papers.arxiv_2312_01804.Defs
import CslibFrontier.Computability.Complexity.Problems.Graph
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.List.GetD

/-!
# Encodings, Polynomial-Time Graph Primitives, NP Membership, and FPT Tower Padding

This module defines concrete finite encodings for preference graphs (`DigraphRep`) and
`CG Min-Max Dissatisfaction` decision instances (`MinMaxInstance`), establishes polynomial-time
graph primitives (reachability, DAG recognition, degree/class checks), proves `MinMaxProblem ∈ NP`,
and establishes the tower-padding theorem for `Cslib.Complexity.FPT`.

## Main definitions

* `Papers.arxiv_2312_01804.DigraphRep`, `Papers.arxiv_2312_01804.encDigraphRep`: explicit
  finite digraph representation on `Fin numVertices` encoded with unary vertex count and binary arc
  list.
* `Papers.arxiv_2312_01804.MinMaxInstance`, `Papers.arxiv_2312_01804.encMinMax`: decision
  problem instance `(G, k, d)` with binary `k` and `d`.
* `Papers.arxiv_2312_01804.MinMaxProblem`, `Papers.arxiv_2312_01804.MinMaxFixedK`,
  `Papers.arxiv_2312_01804.MinMaxRestricted`, `Papers.arxiv_2312_01804.MinMaxWidthTwo`,
  `Papers.arxiv_2312_01804.MinMaxOutStars`, `Papers.arxiv_2312_01804.MinMaxOutForest`:
  decision languages for `CG Min-Max Dissatisfaction` and its graph-class restrictions.
* `Papers.arxiv_2312_01804.tower`: iterated power-of-two function for FPT padding.

## Main results

* `Papers.arxiv_2312_01804.computableInPolyTime_reachFrom`: polynomial-time reachability table
  for `DigraphRep`.
* `Papers.arxiv_2312_01804.minMaxProblem_mem_NP`: `MinMaxProblem ∈ NP encMinMax`.
* `Papers.arxiv_2312_01804.mem_FPT_of_tower_pad`: any problem decided in polynomial time given
  a unary budget `tower r (ν a)` (with `ν ≤ μ` polytime in unary) belongs to `FPT enc μ`.
-/

public section

namespace Papers.arxiv_2312_01804

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Concrete Digraph and Instance Encodings -/

/-- An explicit finite directed graph on vertices `{0, ..., numVertices - 1}` given by its vertex
count and list of directed arcs. -/
@[ext]
structure DigraphRep where
  /-- Number of vertices `n = |V|`. -/
  numVertices : ℕ
  /-- List of directed arcs `(u, v)`. -/
  arcs : List (ℕ × ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `DigraphRep`: `numVertices` in unary (reflecting explicit vertex representation of
size `Θ(|V| + |A| log |V|)`) and `arcs` as a list of binary pairs. -/
enc_structure encDigraphRep : DigraphRep where
  numVertices : encUnary,
  arcs : (encList (encPair encNat encNat))

/-- The Mathlib `Digraph` on `Fin G.numVertices` determined by `G : DigraphRep`. -/
def DigraphRep.toDigraph (G : DigraphRep) : Digraph (Fin G.numVertices) where
  Adj u v := (u.val, v.val) ∈ G.arcs

instance (G : DigraphRep) : DecidableRel G.toDigraph.Adj :=
  fun u v => inferInstanceAs (Decidable ((u.val, v.val) ∈ G.arcs))

/-- An instance of the decision problem `CG Min-Max Dissatisfaction`: a preference graph `G`,
number of agents `k`, and dissatisfaction threshold `d`. -/
@[ext]
structure MinMaxInstance where
  /-- The common preference graph `G = (V, A)`. -/
  graph : DigraphRep
  /-- The number `k` of agents. -/
  numAgents : ℕ
  /-- The maximum allowed dissatisfaction threshold `d`. -/
  threshold : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `MinMaxInstance`: explicit preference graph plus binary `numAgents` and
`threshold`. -/
enc_structure encMinMax : MinMaxInstance where
  graph : encDigraphRep,
  numAgents : encNat,
  threshold : encNat

/-- The general decision language `CG Min-Max Dissatisfaction`. -/
def MinMaxProblem : Set MinMaxInstance :=
  {inst | IsDAG inst.graph.toDigraph ∧
    MinMaxFeasible inst.graph.toDigraph inst.numAgents inst.threshold}

/-- `CG Min-Max Dissatisfaction` restricted to a fixed number `k` of agents. -/
def MinMaxFixedK (k : ℕ) : Set MinMaxInstance :=
  {inst | inst.numAgents = k ∧ inst ∈ MinMaxProblem}

/-- `CG Min-Max Dissatisfaction` restricted to `k` agents and preference graphs with no directed
path of length two and maximum in-degree at most 2 (Theorem `th:3agents`). -/
def MinMaxRestricted (k : ℕ) : Set MinMaxInstance :=
  {inst | inst.numAgents = k ∧ HasNoPathOfLengthTwo inst.graph.toDigraph ∧
    MaxInDegreeLe inst.graph.toDigraph 2 ∧ inst ∈ MinMaxProblem}

/-- `CG Min-Max Dissatisfaction` restricted to preference graphs of width at most 2
(Theorem `th:width-two-MINMAX-MINSUM`). -/
def MinMaxWidthTwo : Set MinMaxInstance :=
  {inst | HasWidthLe inst.graph.toDigraph 2 ∧ inst ∈ MinMaxProblem}

/-- `CG Min-Max Dissatisfaction` restricted to collections of out-stars
(Theorem `th:minmax-out-stars`). -/
def MinMaxOutStars : Set MinMaxInstance :=
  {inst | IsOutStarCollection inst.graph.toDigraph ∧ inst ∈ MinMaxProblem}

/-- `CG Min-Max Dissatisfaction` restricted to a constant number `k` of agents and out-forests
(Theorem `th:same-tree-const-MINMAX`). -/
def MinMaxOutForest (k : ℕ) : Set MinMaxInstance :=
  {inst | inst.numAgents = k ∧ IsOutForest inst.graph.toDigraph ∧ inst ∈ MinMaxProblem}

theorem mem_minMaxProblem_iff {inst : MinMaxInstance} :
    inst ∈ MinMaxProblem ↔
      IsDAG inst.graph.toDigraph ∧
        MinMaxFeasible inst.graph.toDigraph inst.numAgents inst.threshold :=
  Iff.rfl

theorem mem_minMaxFixedK_iff {k : ℕ} {inst : MinMaxInstance} :
    inst ∈ MinMaxFixedK k ↔ inst.numAgents = k ∧ inst ∈ MinMaxProblem :=
  Iff.rfl

theorem mem_minMaxRestricted_iff {k : ℕ} {inst : MinMaxInstance} :
    inst ∈ MinMaxRestricted k ↔
      inst.numAgents = k ∧ HasNoPathOfLengthTwo inst.graph.toDigraph ∧
        MaxInDegreeLe inst.graph.toDigraph 2 ∧ inst ∈ MinMaxProblem :=
  Iff.rfl

theorem mem_minMaxWidthTwo_iff {inst : MinMaxInstance} :
    inst ∈ MinMaxWidthTwo ↔ HasWidthLe inst.graph.toDigraph 2 ∧ inst ∈ MinMaxProblem :=
  Iff.rfl

theorem mem_minMaxOutStars_iff {inst : MinMaxInstance} :
    inst ∈ MinMaxOutStars ↔ IsOutStarCollection inst.graph.toDigraph ∧ inst ∈ MinMaxProblem :=
  Iff.rfl

theorem mem_minMaxOutForest_iff {k : ℕ} {inst : MinMaxInstance} :
    inst ∈ MinMaxOutForest k ↔
      inst.numAgents = k ∧ IsOutForest inst.graph.toDigraph ∧ inst ∈ MinMaxProblem :=
  Iff.rfl

theorem numVertices_le_encDigraphRep (G : DigraphRep) :
    G.numVertices ≤ (encDigraphRep G).length := by
  have h := encDigraphRep_numVertices_length_le G
  simpa only [encUnary_apply, List.length_replicate] using h

theorem numVertices_le_encMinMax (inst : MinMaxInstance) :
    inst.graph.numVertices ≤ (encMinMax inst).length :=
  (numVertices_le_encDigraphRep inst.graph).trans (encMinMax_graph_length_le inst)

/-! ### Executable Adjacency and Reachability -/

/-- Executable arc test in `DigraphRep`. -/
def DigraphRep.adjBool (G : DigraphRep) (u v : ℕ) : Bool :=
  G.arcs.any fun e => e.1 == u && e.2 == v

theorem DigraphRep.adjBool_eq_true_iff (G : DigraphRep) (u v : ℕ) :
    G.adjBool u v = true ↔ (u, v) ∈ G.arcs := by
  simp [DigraphRep.adjBool]

theorem DigraphRep.adjBool_fin_eq_true_iff (G : DigraphRep) (u v : Fin G.numVertices) :
    G.adjBool u.val v.val = true ↔ G.toDigraph.Adj u v := by
  simp [DigraphRep.adjBool, DigraphRep.toDigraph]

/-- Polynomial-time computability of `DigraphRep.adjBool` with unary vertex indices. -/
theorem computableInPolyTime_adjBool_unary :
    ComputableInPolyTime (fun p : (DigraphRep × ℕ) × ℕ => p.1.1.adjBool p.1.2 p.2)
      (encPair (encPair encDigraphRep encUnary) encUnary) encBool := by
  have harcs : ComputableInPolyTime
      (fun p : (DigraphRep × ℕ) × ℕ => p.1.1.arcs)
      (encPair (encPair encDigraphRep encUnary) encUnary) (encList (encPair encNat encNat)) := by
    fun_prop
  have htest : ComputableInPolyTime
      (fun q : ((DigraphRep × ℕ) × ℕ) × (ℕ × ℕ) =>
        q.2.1 == q.1.1.2 && q.2.2 == q.1.2)
      (encPair (encPair (encPair encDigraphRep encUnary) encUnary) (encPair encNat encNat))
      encBool := by
    have hu : ComputableInPolyTime
        (fun q : ((DigraphRep × ℕ) × ℕ) × (ℕ × ℕ) => q.1.1.2)
        (encPair (encPair (encPair encDigraphRep encUnary) encUnary) (encPair encNat encNat))
        encNat :=
      unary_to_binary.comp (by fun_prop)
    have hv : ComputableInPolyTime
        (fun q : ((DigraphRep × ℕ) × ℕ) × (ℕ × ℕ) => q.1.2)
        (encPair (encPair (encPair encDigraphRep encUnary) encUnary) (encPair encNat encNat))
        encNat :=
      unary_to_binary.comp (by fun_prop)
    exact bool_and'
      (beq (by fun_prop : ComputableInPolyTime (fun q : ((DigraphRep × ℕ) × ℕ) × (ℕ × ℕ) => q.2.1)
        _ encNat) hu)
      (beq (by fun_prop : ComputableInPolyTime (fun q : ((DigraphRep × ℕ) × ℕ) × (ℕ × ℕ) => q.2.2)
        _ encNat) hv)
  exact anyWithInput harcs htest

/-- One BFS-relaxation step on a reachability bitvector of length `G.numVertices`. -/
def DigraphRep.reachStep (G : DigraphRep) (cur : List Bool) : List Bool :=
  (List.range G.numVertices).map fun v =>
    cur.getD v false ||
      (List.range G.numVertices).any fun u => cur.getD u false && G.adjBool u v

/-- Reachability bitvector from vertex `s` computed by `G.numVertices` relaxation rounds. -/
def DigraphRep.reachFrom (G : DigraphRep) (s : ℕ) : List Bool :=
  (DigraphRep.reachStep G)^[G.numVertices] ((List.range G.numVertices).map fun v => v == s)

theorem DigraphRep.length_reachStep (G : DigraphRep) (cur : List Bool) :
    (G.reachStep cur).length = G.numVertices := by
  simp [DigraphRep.reachStep]

theorem DigraphRep.length_reachFrom (G : DigraphRep) (s : ℕ) :
    (G.reachFrom s).length = G.numVertices := by
  have hiter : ∀ (t : ℕ) (init : List Bool),
      init.length = G.numVertices → ((G.reachStep)^[t] init).length = G.numVertices := by
    intro t
    induction t with
    | zero => intro init h; simpa using h
    | succ t _ =>
      intro init _
      rw [Function.iterate_succ_apply']
      exact G.length_reachStep _
  exact hiter G.numVertices _ (by simp)

private theorem reachIter_getD_iff (G : DigraphRep) (s : ℕ) (hs : s < G.numVertices) :
    ∀ (t : ℕ) (v : ℕ) (hv : v < G.numVertices),
      (((G.reachStep)^[t] ((List.range G.numVertices).map fun w => w == s)).getD v false = true) ↔
        ∃ p : List (Fin G.numVertices),
          IsDirectedWalk G.toDigraph p ∧ p.length ≤ t + 1 ∧
          p.head? = some ⟨s, hs⟩ ∧ p.getLast? = some ⟨v, hv⟩ := by
  intro t
  induction t with
  | zero =>
    intro v hv
    simp only [Function.iterate_zero, id_eq, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range hv, Option.map_some, Option.getD_some,
      beq_iff_eq]
    constructor
    · intro hvs
      subst hvs
      exact ⟨[⟨v, hv⟩], (isDirectedWalk_singleton _ _).mpr trivial, le_rfl, rfl, rfl⟩
    · rintro ⟨p, hwalk, hlen, hhead, hlast⟩
      cases p with
      | nil => exact absurd hwalk (by simp)
      | cons a rest =>
        cases rest with
        | nil =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast
          have := hhead.symm.trans hlast
          exact congrArg Fin.val this.symm
        | cons b tl => simp at hlen
  | succ t ih =>
    intro v hv
    rw [Function.iterate_succ_apply']
    set cur := (G.reachStep)^[t] ((List.range G.numVertices).map fun w => w == s)
    simp only [DigraphRep.reachStep, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hv, Option.map_some, Option.getD_some, Bool.or_eq_true,
      List.any_eq_true, List.mem_range, Bool.and_eq_true]
    constructor
    · rintro (hcur | ⟨u, hu, hcu, hadj⟩)
      · obtain ⟨p, hwalk, hlen, hh, hl⟩ :=
          (ih v hv).mp (by simpa [List.getD_eq_getElem?_getD] using hcur)
        exact ⟨p, hwalk, Nat.le_succ_of_le hlen, hh, hl⟩
      · obtain ⟨p, hwalk, hlen, hh, hl⟩ :=
          (ih u hu).mp (by simpa [List.getD_eq_getElem?_getD] using hcu)
        have huv : G.toDigraph.Adj ⟨u, hu⟩ ⟨v, hv⟩ :=
          (G.adjBool_fin_eq_true_iff ⟨u, hu⟩ ⟨v, hv⟩).mp hadj
        refine ⟨p ++ [⟨v, hv⟩], ?_, by simp; omega, ?_, by simp⟩
        · rw [isDirectedWalk_iff_chain] at hwalk ⊢
          refine ⟨by simp, hwalk.2.append (List.isChain_singleton _) fun x hx y hy => ?_⟩
          simp only [Option.mem_def] at hx hy
          rw [hl] at hx
          rw [Option.some.inj hx.symm, Option.some.inj hy.symm]
          exact huv
        · cases p with
          | nil => simp at hh
          | cons x xs => simpa using hh
    · rintro ⟨p, hwalk, hlen, hh, hl⟩
      by_cases hshort : p.length ≤ t + 1
      · exact Or.inl (by
          simpa [List.getD_eq_getElem?_getD] using (ih v hv).mpr ⟨p, hwalk, hshort, hh, hl⟩)
      · right
        induction p using List.reverseRecOn with
        | nil => exact absurd hwalk (by simp)
        | append_singleton l last _ =>
          have hlast_eq : last = ⟨v, hv⟩ := Option.some.inj (by simpa using hl)
          subst hlast_eq
          cases l with
          | nil => simp at hshort
          | cons a as =>
            have hch := List.isChain_append.mp (isDirectedWalk_iff_chain.mp hwalk).2
            set u := (a :: as).getLast (by simp)
            have huv : G.toDigraph.Adj u ⟨v, hv⟩ :=
              hch.2.2 u (by simp [u, List.getLast?_eq_some_getLast]) ⟨v, hv⟩ (by simp)
            refine ⟨u.val, u.isLt, ?_, (G.adjBool_fin_eq_true_iff u ⟨v, hv⟩).mpr huv⟩
            have hlen' : (a :: as).length ≤ t + 1 := by
              have hl : (a :: as ++ [(⟨v, hv⟩ : Fin G.numVertices)]).length =
                  (a :: as).length + 1 := by
                simp
              omega
            have hcu : cur.getD u.val false = true :=
              (ih u.val u.isLt).mpr ⟨a :: as, isDirectedWalk_iff_chain.mpr ⟨by simp, hch.1⟩,
                hlen', by simpa using hh, List.getLast?_eq_some_getLast (by simp)⟩
            simpa [List.getD_eq_getElem?_getD] using hcu

/-- Exact specification of `DigraphRep.reachFrom`: bit `v` is set iff `v` is reachable from `s`. -/
theorem DigraphRep.reachFrom_getD_eq_true_iff (G : DigraphRep) (s v : Fin G.numVertices) :
    (G.reachFrom s.val).getD v.val false = true ↔ Reaches G.toDigraph s v := by
  rw [DigraphRep.reachFrom, reachIter_getD_iff G s.val s.isLt G.numVertices v.val v.isLt]
  constructor
  · rintro ⟨p, hwalk, _, hh, hl⟩
    exact reaches_of_isDirectedWalk hwalk hh hl
  · intro h
    obtain ⟨p, hp, hh, hl⟩ := reaches_iff_exists_directedPath.mp h
    obtain ⟨hwalk, hnodup⟩ := isDirectedPath_iff.mp hp
    have hlen : p.length ≤ G.numVertices := by
      have hcard := hnodup.length_le_card
      simpa using hcard
    exact ⟨p, hwalk, Nat.le_succ_of_le hlen, hh, hl⟩

/-- Executable strict reachability test (`StrictReaches G.toDigraph`). -/
def DigraphRep.strictReachBool (G : DigraphRep) (u v : ℕ) : Bool :=
  (List.range G.numVertices).any fun w => G.adjBool u w && (G.reachFrom w).getD v false

theorem DigraphRep.strictReachBool_eq_true_iff (G : DigraphRep) (u v : Fin G.numVertices) :
    G.strictReachBool u.val v.val = true ↔ StrictReaches G.toDigraph u v := by
  simp only [DigraphRep.strictReachBool, List.any_eq_true, List.mem_range, Bool.and_eq_true]
  rw [strictReaches_iff_exists_adj_reaches]
  constructor
  · rintro ⟨w, hw, hadj, hreach⟩
    exact ⟨⟨w, hw⟩, (G.adjBool_fin_eq_true_iff u ⟨w, hw⟩).mp hadj,
      (G.reachFrom_getD_eq_true_iff ⟨w, hw⟩ v).mp hreach⟩
  · rintro ⟨w, huw, hwv⟩
    exact ⟨w.val, w.isLt, (G.adjBool_fin_eq_true_iff u w).mpr huw,
      (G.reachFrom_getD_eq_true_iff w v).mpr hwv⟩

/-- Executable DAG test. -/
def DigraphRep.isDAGBool (G : DigraphRep) : Bool :=
  (List.range G.numVertices).all fun v => !G.strictReachBool v v

theorem DigraphRep.isDAGBool_eq_true_iff (G : DigraphRep) :
    G.isDAGBool = true ↔ IsDAG G.toDigraph := by
  simp only [DigraphRep.isDAGBool, List.all_eq_true, List.mem_range, Bool.not_eq_true']
  rw [isDAG_iff]
  constructor
  · intro h v hv
    have := h v.val v.isLt
    rw [(G.strictReachBool_eq_true_iff v v).mpr hv] at this
    simp at this
  · intro h v hv
    by_contra hne
    have ht : G.strictReachBool v v = true := by cases h' : G.strictReachBool v v <;> simp_all
    exact h ⟨v, hv⟩ ((G.strictReachBool_eq_true_iff ⟨v, hv⟩ ⟨v, hv⟩).mp ht)

/-- Executable in-degree of vertex `v`. -/
def DigraphRep.inDegBool (G : DigraphRep) (v : ℕ) : ℕ :=
  (List.range G.numVertices).countP fun u => G.adjBool u v

theorem DigraphRep.inDegBool_eq (G : DigraphRep) (v : Fin G.numVertices) :
    G.inDegBool v.val = inDegree G.toDigraph v := by
  classical
  rw [DigraphRep.inDegBool, inDegree_eq_card_inNeighbors, List.countP_eq_length_filter]
  have hnodup : ((List.range G.numVertices).filter fun u => G.adjBool u v.val).Nodup :=
    List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  refine Finset.card_bij (fun (u : ℕ) hu => (⟨u, ?_⟩ : Fin G.numVertices)) ?_ ?_ ?_
  · simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hu
    exact hu.1
  · intro u hu
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hu
    rw [mem_inNeighbors]
    exact (G.adjBool_fin_eq_true_iff ⟨u, hu.1⟩ v).mp hu.2
  · intro u₁ _ u₂ _ heq
    exact congrArg Fin.val heq
  · intro u hu
    rw [mem_inNeighbors] at hu
    refine ⟨u.val, ?_, Fin.eta u u.isLt⟩
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range]
    exact ⟨u.isLt, (G.adjBool_fin_eq_true_iff u v).mpr hu⟩

/-- Executable check that `G` has no directed path of length two. -/
def DigraphRep.hasNoPathLen2Bool (G : DigraphRep) : Bool :=
  (List.range G.numVertices).all fun u =>
    (List.range G.numVertices).all fun v =>
      !(G.adjBool u v) ||
        (List.range G.numVertices).all fun w => !(G.adjBool v w)

theorem DigraphRep.hasNoPathLen2Bool_eq_true_iff (G : DigraphRep) :
    G.hasNoPathLen2Bool = true ↔ HasNoPathOfLengthTwo G.toDigraph := by
  simp only [DigraphRep.hasNoPathLen2Bool, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true']
  rw [hasNoPathOfLengthTwo_iff]
  constructor
  · intro h u v w huv hvw
    rcases h u.val u.isLt v.val v.isLt with h1 | h2
    · rw [(G.adjBool_fin_eq_true_iff u v).mpr huv] at h1; simp at h1
    · have := h2 w.val w.isLt
      rw [(G.adjBool_fin_eq_true_iff v w).mpr hvw] at this; simp at this
  · intro h u hu v hv
    by_cases huv : G.adjBool u v = true
    · right
      intro w hw
      by_contra hvw
      have hvw' : G.adjBool v w = true := by cases hc : G.adjBool v w <;> simp_all
      exact h ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩
        ((G.adjBool_fin_eq_true_iff ⟨u, hu⟩ ⟨v, hv⟩).mp huv)
        ((G.adjBool_fin_eq_true_iff ⟨v, hv⟩ ⟨w, hw⟩).mp hvw')
    · left
      cases hc : G.adjBool u v <;> simp_all

/-- Executable check that every vertex has in-degree at most `d`. -/
def DigraphRep.maxInDegLeBool (G : DigraphRep) (d : ℕ) : Bool :=
  (List.range G.numVertices).all fun v => decide (G.inDegBool v ≤ d)

theorem DigraphRep.maxInDegLeBool_eq_true_iff (G : DigraphRep) (d : ℕ) :
    G.maxInDegLeBool d = true ↔ MaxInDegreeLe G.toDigraph d := by
  simp only [DigraphRep.maxInDegLeBool, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  rw [maxInDegreeLe_iff]
  constructor
  · intro h v
    simpa [G.inDegBool_eq v] using h v.val v.isLt
  · intro h v hv
    simpa [G.inDegBool_eq ⟨v, hv⟩] using h ⟨v, hv⟩

/-- Executable out-forest recognizer. -/
def DigraphRep.isOutForestBool (G : DigraphRep) : Bool :=
  G.isDAGBool && G.maxInDegLeBool 1

theorem DigraphRep.isOutForestBool_eq_true_iff (G : DigraphRep) :
    G.isOutForestBool = true ↔ IsOutForest G.toDigraph := by
  rw [DigraphRep.isOutForestBool, Bool.and_eq_true, G.isDAGBool_eq_true_iff,
    G.maxInDegLeBool_eq_true_iff, isOutForest_iff]

/-- Executable out-star-collection recognizer. -/
def DigraphRep.isOutStarCollectionBool (G : DigraphRep) : Bool :=
  G.isOutForestBool && G.hasNoPathLen2Bool

theorem DigraphRep.isOutStarCollectionBool_eq_true_iff (G : DigraphRep) :
    G.isOutStarCollectionBool = true ↔ IsOutStarCollection G.toDigraph := by
  rw [DigraphRep.isOutStarCollectionBool, Bool.and_eq_true, G.isOutForestBool_eq_true_iff,
    G.hasNoPathLen2Bool_eq_true_iff, isOutStarCollection_iff]

/-! ### Polynomial-Time Certificates for Graph Primitives -/

/-- `DigraphRep.reachStep` is computable in polynomial time. -/
theorem computableInPolyTime_reachStep :
    ComputableInPolyTime (fun p : DigraphRep × List Bool => p.1.reachStep p.2)
      (encPair encDigraphRep encBits) encBits := by
  have hrange : ComputableInPolyTime (fun p : DigraphRep × List Bool => List.range p.1.numVertices)
      (encPair encDigraphRep encBits) (encList encUnary) :=
    range.comp (by fun_prop)
  have hgetV : ComputableInPolyTime
      (fun q : (DigraphRep × List Bool) × ℕ => q.1.2.getD q.2 false)
      (encPair (encPair encDigraphRep encBits) encUnary) encBool :=
    bitsGetDWithInput (by fun_prop) (by fun_prop) false
  have hinner : ComputableInPolyTime
      (fun q : (DigraphRep × List Bool) × ℕ =>
        (List.range q.1.1.numVertices).any fun u => q.1.2.getD u false && q.1.1.adjBool u q.2)
      (encPair (encPair encDigraphRep encBits) encUnary) encBool := by
    have hr : ComputableInPolyTime
        (fun q : (DigraphRep × List Bool) × ℕ => List.range q.1.1.numVertices)
        (encPair (encPair encDigraphRep encBits) encUnary) (encList encUnary) :=
      range.comp (by fun_prop)
    have htest : ComputableInPolyTime
        (fun r : ((DigraphRep × List Bool) × ℕ) × ℕ =>
          r.1.1.2.getD r.2 false && r.1.1.1.adjBool r.2 r.1.2)
        (encPair (encPair (encPair encDigraphRep encBits) encUnary) encUnary) encBool :=
      bool_and'
        (bitsGetDWithInput (by fun_prop) (by fun_prop) false)
        (computableInPolyTime_adjBool_unary.comp
          (g := fun r : ((DigraphRep × List Bool) × ℕ) × ℕ => ((r.1.1.1, r.2), r.1.2))
          (by fun_prop))
    exact anyWithInput hr htest
  exact mapToBitsWithInput hrange (bool_or' hgetV hinner)

/-- `DigraphRep.reachFrom` is computable in polynomial time. -/
theorem computableInPolyTime_reachFrom :
    ComputableInPolyTime (fun p : DigraphRep × ℕ => p.1.reachFrom p.2)
      (encPair encDigraphRep encUnary) encBits := by
  have hcount : ComputableInPolyTime (fun p : DigraphRep × ℕ => p.1.numVertices)
      (encPair encDigraphRep encUnary) encUnary := by fun_prop
  have hinit : ComputableInPolyTime
      (fun p : DigraphRep × ℕ => (List.range p.1.numVertices).map fun v => v == p.2)
      (encPair encDigraphRep encUnary) encBits := by
    have hr : ComputableInPolyTime (fun p : DigraphRep × ℕ => List.range p.1.numVertices)
        (encPair encDigraphRep encUnary) (encList encUnary) := range.comp hcount
    exact mapToBitsWithInput hr (unary_beq (by fun_prop) (by fun_prop))
  have hstep : ComputableInPolyTime
      (fun q : (DigraphRep × ℕ) × List Bool => q.1.1.reachStep q.2)
      (encPair (encPair encDigraphRep encUnary) encBits) encBits :=
    computableInPolyTime_reachStep.comp
      (g := fun q : (DigraphRep × ℕ) × List Bool => (q.1.1, q.2)) (by fun_prop)
  refine iterateWithInput_of_bounded_growth hcount hinit hstep
    (growth := fun p => p.1.numVertices) ⟨hcount.polyBounded, ?_⟩
  intro p cur
  simp only [encBits_apply, DigraphRep.length_reachStep]
  omega

/-- `DigraphRep.strictReachBool` is computable in polynomial time. -/
theorem computableInPolyTime_strictReachBool :
    ComputableInPolyTime (fun p : (DigraphRep × ℕ) × ℕ => p.1.1.strictReachBool p.1.2 p.2)
      (encPair (encPair encDigraphRep encUnary) encUnary) encBool := by
  have hr : ComputableInPolyTime
      (fun p : (DigraphRep × ℕ) × ℕ => List.range p.1.1.numVertices)
      (encPair (encPair encDigraphRep encUnary) encUnary) (encList encUnary) :=
    range.comp (by fun_prop)
  have htest : ComputableInPolyTime
      (fun q : ((DigraphRep × ℕ) × ℕ) × ℕ =>
        q.1.1.1.adjBool q.1.1.2 q.2 && (q.1.1.1.reachFrom q.2).getD q.1.2 false)
      (encPair (encPair (encPair encDigraphRep encUnary) encUnary) encUnary) encBool :=
    bool_and'
      (computableInPolyTime_adjBool_unary.comp
        (g := fun q : ((DigraphRep × ℕ) × ℕ) × ℕ => ((q.1.1.1, q.1.1.2), q.2)) (by fun_prop))
      (bitsGetDWithInput
        (computableInPolyTime_reachFrom.comp
          (g := fun q : ((DigraphRep × ℕ) × ℕ) × ℕ => (q.1.1.1, q.2)) (by fun_prop))
        (by fun_prop) false)
  exact anyWithInput hr htest

/-- `DigraphRep.isDAGBool` is computable in polynomial time. -/
theorem computableInPolyTime_isDAGBool :
    ComputableInPolyTime DigraphRep.isDAGBool encDigraphRep encBool := by
  have hr : ComputableInPolyTime (fun G : DigraphRep => List.range G.numVertices)
      encDigraphRep (encList encUnary) := range.comp (by fun_prop)
  exact allWithInput hr (bool_not.comp (computableInPolyTime_strictReachBool.comp
    (g := fun q : DigraphRep × ℕ => ((q.1, q.2), q.2)) (by fun_prop)))

/-- `DigraphRep.inDegBool` is computable in polynomial time (returning unary). -/
theorem computableInPolyTime_inDegBool :
    ComputableInPolyTime (fun p : DigraphRep × ℕ => p.1.inDegBool p.2)
      (encPair encDigraphRep encUnary) encUnary := by
  have hr : ComputableInPolyTime (fun p : DigraphRep × ℕ => List.range p.1.numVertices)
      (encPair encDigraphRep encUnary) (encList encUnary) := range.comp (by fun_prop)
  exact countPWithInput hr (computableInPolyTime_adjBool_unary.comp
    (g := fun q : (DigraphRep × ℕ) × ℕ => ((q.1.1, q.2), q.1.2)) (by fun_prop))

/-- `DigraphRep.hasNoPathLen2Bool` is computable in polynomial time. -/
theorem computableInPolyTime_hasNoPathLen2Bool :
    ComputableInPolyTime DigraphRep.hasNoPathLen2Bool encDigraphRep encBool := by
  have hr : ComputableInPolyTime (fun G : DigraphRep => List.range G.numVertices)
      encDigraphRep (encList encUnary) := range.comp (by fun_prop)
  have hinner : ComputableInPolyTime
      (fun q : (DigraphRep × ℕ) × ℕ =>
        !(q.1.1.adjBool q.1.2 q.2) ||
          (List.range q.1.1.numVertices).all fun w => !(q.1.1.adjBool q.2 w))
      (encPair (encPair encDigraphRep encUnary) encUnary) encBool :=
    bool_or'
      (bool_not.comp computableInPolyTime_adjBool_unary)
      (allWithInput (range.comp (by fun_prop))
        (bool_not.comp (computableInPolyTime_adjBool_unary.comp
          (g := fun r : ((DigraphRep × ℕ) × ℕ) × ℕ => ((r.1.1.1, r.1.2), r.2)) (by fun_prop))))
  exact allWithInput hr (allWithInput (range.comp (by fun_prop)) hinner)

/-- `DigraphRep.maxInDegLeBool` is computable in polynomial time for any constant bound `d`. -/
theorem computableInPolyTime_maxInDegLeBool (d : ℕ) :
    ComputableInPolyTime (fun G : DigraphRep => G.maxInDegLeBool d) encDigraphRep encBool := by
  have hr : ComputableInPolyTime (fun G : DigraphRep => List.range G.numVertices)
      encDigraphRep (encList encUnary) := range.comp (by fun_prop)
  exact allWithInput hr (unary_le' computableInPolyTime_inDegBool (const d))

/-- `DigraphRep.isOutForestBool` is computable in polynomial time. -/
theorem computableInPolyTime_isOutForestBool :
    ComputableInPolyTime DigraphRep.isOutForestBool encDigraphRep encBool :=
  bool_and' computableInPolyTime_isDAGBool (computableInPolyTime_maxInDegLeBool 1)

/-- `DigraphRep.isOutStarCollectionBool` is computable in polynomial time. -/
theorem computableInPolyTime_isOutStarCollectionBool :
    ComputableInPolyTime DigraphRep.isOutStarCollectionBool encDigraphRep encBool :=
  bool_and' computableInPolyTime_isOutForestBool computableInPolyTime_hasNoPathLen2Bool

/-! ### NP Membership of `CG Min-Max Dissatisfaction` -/

/-- Decodes the agent assigned to vertex `v` from a unary-block certificate `w` of block width
`n = G.numVertices`: a value `< k` denotes that agent, while `≥ k` denotes unassigned. -/
def ownerOf (n : ℕ) (w : List Bool) (v : ℕ) : ℕ :=
  (List.range n).countP fun c => w.getD (n * v + c) false

/-- Verifier for `MinMaxProblem`: checks that `G` is a DAG; if `k > n`, checks `n ≤ d`; otherwise
verifies that the allocation decoded by `ownerOf` gives every agent `i < k` dissatisfaction `≤ d`.
-/
def minMaxVerifier (x : MinMaxInstance × List Bool) : Bool :=
  let G := x.1.graph
  let n := G.numVertices
  let k := x.1.numAgents
  let d := x.1.threshold
  G.isDAGBool &&
    if decide (n < k) then
      decide (n ≤ d)
    else
      let k' := min n k
      (List.range k').all fun i =>
        let undom := (List.range n).countP fun u =>
          !((List.range n).any fun v =>
            ownerOf n x.2 v == i && (G.reachFrom v).getD u false)
        decide (undom ≤ d)

theorem isVerifier_minMaxVerifier :
    IsVerifier encMinMax (Polynomial.X ^ 2) minMaxVerifier MinMaxProblem := by
  rintro ⟨G, k, d⟩
  let inst : MinMaxInstance := ⟨G, k, d⟩
  set n := G.numVertices
  simp only [mem_minMaxProblem_iff, Polynomial.eval_pow, Polynomial.eval_X, minMaxVerifier,
    Bool.and_eq_true]
  constructor
  · rintro ⟨hDAG, hfeas⟩
    have hDAGb : G.isDAGBool = true := (G.isDAGBool_eq_true_iff).mpr hDAG
    by_cases hnk : n < k
    · have hnd : n ≤ d := by
        have := (minMaxFeasible_iff_of_gt_card G.toDigraph (by simpa [n] using hnk)).mp hfeas
        simpa [n] using this
      refine ⟨List.replicate ((encMinMax inst).length ^ 2) false, by simp [inst], hDAGb, ?_⟩
      rw [ite_eq_left (by simp [n, hnk])]
      exact decide_eq_true hnd
    · have hkn : k ≤ n := Nat.le_of_not_lt hnk
      obtain ⟨π, hπ⟩ := minMaxFeasible_iff.mp hfeas
      -- Encode the owner of each vertex `v < n`: `i.val` if `v ∈ π.items i`, else `n`.
      classical
      let own : ℕ → ℕ := fun v =>
        if hv : v < n then
          if hex : ∃ i : Fin k, ⟨v, hv⟩ ∈ π.items i then (Classical.choose hex).val else n
        else n
      let N := (encMinMax inst).length ^ 2
      let w := unaryBlocks n N own
      have hlen_n : n ≤ (encMinMax inst).length := numVertices_le_encMinMax inst
      have hown_le : ∀ v, own v ≤ n := by
        intro v
        dsimp only [own]
        split_ifs with hv hex
        · exact (Classical.choose hex).isLt.le.trans hkn
        · exact le_rfl
        · exact le_rfl
      have hownerOf : ∀ v < n, ownerOf n w v = own v := by
        intro v hv
        have hmul : n * (v + 1) ≤ N := by
          calc n * (v + 1) ≤ n * n := Nat.mul_le_mul_left n hv
            _ = n ^ 2 := (sq n).symm
            _ ≤ (encMinMax inst).length ^ 2 := Nat.pow_le_pow_left hlen_n 2
        exact countP_unaryBlocks (hown_le v) hmul
      have hown_eq_iff : ∀ (v : Fin n) (i : Fin k), own v.val = i.val ↔ v ∈ π.items i := by
        intro v i
        dsimp only [own]
        split_ifs with hv hex
        · have hmem : v ∈ π.items (Classical.choose hex) := Classical.choose_spec hex
          constructor
          · intro heq
            have hji : Classical.choose hex = i := Fin.ext heq
            exact hji ▸ hmem
          · intro hvi
            by_contra hne
            have hdisj :=
              π.pairwiseDisjoint (Classical.choose hex) i (fun h => hne (congrArg Fin.val h))
            exact Finset.disjoint_left.mp hdisj hmem hvi
        · constructor
          · intro heq
            exact absurd (heq ▸ i.isLt) (Nat.not_lt.mpr hkn)
          · intro hvi
            exact absurd ⟨i, hvi⟩ hex
        · exact absurd v.isLt hv
      refine ⟨w, length_unaryBlocks .., hDAGb, ?_⟩
      rw [ite_eq_right (by simp [n, hnk]), Nat.min_eq_right hkn]
      simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
      intro i hi
      let fi : Fin k := ⟨i, hi⟩
      -- Count of undominated vertices equals `dissatisfaction G.toDigraph π fi`.
      have hcount :
          ((List.range n).countP fun u =>
            !((List.range n).any fun v => ownerOf n w v == i && (G.reachFrom v).getD u false)) =
            dissatisfaction G.toDigraph π fi := by
        rw [dissatisfaction_eq_card_sdiff, List.countP_eq_length_filter,
          ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
        refine Finset.card_bij (fun u hu => (⟨u, ?_⟩ : Fin n)) ?_ ?_ ?_
        · simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hu
          exact hu.1
        · intro u hu
          simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.not_eq_true',
            List.any_eq_false, Bool.and_eq_true, beq_iff_eq] at hu
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_dominatedSet, not_exists,
            not_and]
          intro v hv hvu
          have h1 := hu.2 v.val v.isLt
          rw [hownerOf v.val v.isLt, (hown_eq_iff v fi).mpr hv] at h1
          have h2 := (G.reachFrom_getD_eq_true_iff v ⟨u, hu.1⟩).mpr hvu
          exact h1 ⟨rfl, h2⟩
        · intro _ _ _ _ heq
          exact congrArg Fin.val heq
        · intro u hu
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_dominatedSet, not_exists,
            not_and] at hu
          refine ⟨u.val, ?_, Fin.eta u u.isLt⟩
          simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.not_eq_true',
            List.any_eq_false, Bool.and_eq_true, beq_iff_eq]
          refine ⟨u.isLt, fun v hv ⟨hvo, hvu⟩ => ?_⟩
          rw [hownerOf v hv] at hvo
          exact hu ⟨v, hv⟩ ((hown_eq_iff ⟨v, hv⟩ fi).mp hvo)
            ((G.reachFrom_getD_eq_true_iff ⟨v, hv⟩ u).mp hvu)
      exact hcount.trans_le (hπ fi)
  · rintro ⟨w, -, hDAGb, hchk⟩
    refine ⟨(G.isDAGBool_eq_true_iff).mp hDAGb, ?_⟩
    by_cases hnk : n < k
    · rw [ite_eq_left (by simp [n, hnk]), decide_eq_true_eq] at hchk
      exact minMaxFeasible_of_card_le G.toDigraph k (by simpa [n] using hchk)
    · have hkn : k ≤ n := Nat.le_of_not_lt hnk
      rw [ite_eq_right (by simp [n, hnk]), Nat.min_eq_right hkn] at hchk
      simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hchk
      classical
      let π : Allocation (Fin n) k :=
        { items := fun i => Finset.univ.filter fun v => ownerOf n w v.val = i.val
          pairwiseDisjoint := fun i j hij => by
            rw [Finset.disjoint_left]
            intro v hvi hvj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvi hvj
            exact hij (Fin.ext (hvi.symm.trans hvj)) }
      refine minMaxFeasible_iff.mpr ⟨π, fun i => ?_⟩
      have hcount :
          dissatisfaction G.toDigraph π i =
            ((List.range n).countP fun u =>
              !((List.range n).any fun v =>
                ownerOf n w v == i.val && (G.reachFrom v).getD u false)) := by
        rw [dissatisfaction_eq_card_sdiff, List.countP_eq_length_filter,
          ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
        symm
        refine Finset.card_bij (fun u hu => (⟨u, ?_⟩ : Fin n)) ?_ ?_ ?_
        · simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hu
          exact hu.1
        · intro u hu
          simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.not_eq_true',
            List.any_eq_false, Bool.and_eq_true, beq_iff_eq] at hu
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_dominatedSet, not_exists,
            not_and, π, Finset.mem_filter]
          intro v hv hvu
          exact hu.2 v.val v.isLt ⟨hv, (G.reachFrom_getD_eq_true_iff v ⟨u, hu.1⟩).mpr hvu⟩
        · intro _ _ _ _ heq
          exact congrArg Fin.val heq
        · intro u hu
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_dominatedSet, not_exists,
            not_and, π, Finset.mem_filter] at hu
          refine ⟨u.val, ?_, Fin.eta u u.isLt⟩
          simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.not_eq_true',
            List.any_eq_false, Bool.and_eq_true, beq_iff_eq]
          refine ⟨u.isLt, fun v hv ⟨hvo, hvu⟩ => ?_⟩
          exact hu ⟨v, hv⟩ hvo ((G.reachFrom_getD_eq_true_iff ⟨v, hv⟩ u).mp hvu)
      rw [hcount]
      exact hchk i.val i.isLt

private theorem computableInPolyTime_ownerOf :
    ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ => ownerOf p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encBits) encUnary) encUnary := by
  have hr : ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ => List.range p.1.1)
      (encPair (encPair encUnary encBits) encUnary) (encList encUnary) :=
    range.comp (by fun_prop)
  have hmul : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × ℕ) × ℕ => q.1.1.1 * q.1.2)
      (encPair (encPair (encPair encUnary encBits) encUnary) encUnary) encUnary :=
    unary_mul.comp
      (g := fun q : ((ℕ × List Bool) × ℕ) × ℕ => (q.1.1.1, q.1.2)) (by fun_prop)
  have hidx : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × ℕ) × ℕ => q.1.1.1 * q.1.2 + q.2)
      (encPair (encPair (encPair encUnary encBits) encUnary) encUnary) encUnary :=
    unary_add.comp (hmul.prod (snd _ _))
  exact countPWithInput hr (bitsGetDWithInput (by fun_prop) hidx false)

/-- `minMaxVerifier` is computable in polynomial time. -/
theorem computableInPolyTime_minMaxVerifier :
    ComputableInPolyTime minMaxVerifier (encPair encMinMax encBits) encBool := by
  have hG : ComputableInPolyTime (fun x : MinMaxInstance × List Bool => x.1.graph)
      (encPair encMinMax encBits) encDigraphRep := by fun_prop
  have hn_u : ComputableInPolyTime (fun x : MinMaxInstance × List Bool => x.1.graph.numVertices)
      (encPair encMinMax encBits) encUnary := by fun_prop
  have hn_b : ComputableInPolyTime (fun x : MinMaxInstance × List Bool => x.1.graph.numVertices)
      (encPair encMinMax encBits) encNat := unary_to_binary.comp hn_u
  have hk_b : ComputableInPolyTime (fun x : MinMaxInstance × List Bool => x.1.numAgents)
      (encPair encMinMax encBits) encNat := by fun_prop
  have hd_b : ComputableInPolyTime (fun x : MinMaxInstance × List Bool => x.1.threshold)
      (encPair encMinMax encBits) encNat := by fun_prop
  have hdag : ComputableInPolyTime (fun x : MinMaxInstance × List Bool => x.1.graph.isDAGBool)
      (encPair encMinMax encBits) encBool := computableInPolyTime_isDAGBool.comp hG
  have hcond : ComputableInPolyTime
      (fun x : MinMaxInstance × List Bool => decide (x.1.graph.numVertices < x.1.numAgents))
      (encPair encMinMax encBits) encBool := binary_lt' hn_b hk_b
  have hthen : ComputableInPolyTime
      (fun x : MinMaxInstance × List Bool => decide (x.1.graph.numVertices ≤ x.1.threshold))
      (encPair encMinMax encBits) encBool := binary_le' hn_b hd_b
  have hk'_u : ComputableInPolyTime
      (fun x : MinMaxInstance × List Bool => min x.1.graph.numVertices x.1.numAgents)
      (encPair encMinMax encBits) encUnary := binary_min_unary' hn_u hk_b
  have helse : ComputableInPolyTime
      (fun x : MinMaxInstance × List Bool =>
        (List.range (min x.1.graph.numVertices x.1.numAgents)).all fun i =>
          decide (((List.range x.1.graph.numVertices).countP fun u =>
            !((List.range x.1.graph.numVertices).any fun v =>
              ownerOf x.1.graph.numVertices x.2 v == i &&
                (x.1.graph.reachFrom v).getD u false)) ≤ x.1.threshold))
      (encPair encMinMax encBits) encBool := by
    have hdom_test : ComputableInPolyTime
        (fun r : (((MinMaxInstance × List Bool) × ℕ) × ℕ) × ℕ =>
          ownerOf r.1.1.1.1.graph.numVertices r.1.1.1.2 r.2 == r.1.1.2 &&
            (r.1.1.1.1.graph.reachFrom r.2).getD r.1.2 false)
        (encPair (encPair (encPair (encPair encMinMax encBits) encUnary) encUnary) encUnary)
        encBool :=
      bool_and'
        (unary_beq
          (computableInPolyTime_ownerOf.comp
            (g := fun r : (((MinMaxInstance × List Bool) × ℕ) × ℕ) × ℕ =>
              ((r.1.1.1.1.graph.numVertices, r.1.1.1.2), r.2)) (by fun_prop))
          (by fun_prop))
        (bitsGetDWithInput
          (computableInPolyTime_reachFrom.comp
            (g := fun r : (((MinMaxInstance × List Bool) × ℕ) × ℕ) × ℕ =>
              (r.1.1.1.1.graph, r.2)) (by fun_prop))
          (by fun_prop) false)
    have hnotdom : ComputableInPolyTime
        (fun q : ((MinMaxInstance × List Bool) × ℕ) × ℕ =>
          !((List.range q.1.1.1.graph.numVertices).any fun v =>
            ownerOf q.1.1.1.graph.numVertices q.1.1.2 v == q.1.2 &&
              (q.1.1.1.graph.reachFrom v).getD q.2 false))
        (encPair (encPair (encPair encMinMax encBits) encUnary) encUnary) encBool :=
      bool_not.comp (anyWithInput (range.comp (by fun_prop)) hdom_test)
    have hundom : ComputableInPolyTime
        (fun p : (MinMaxInstance × List Bool) × ℕ =>
          (List.range p.1.1.graph.numVertices).countP fun u =>
            !((List.range p.1.1.graph.numVertices).any fun v =>
              ownerOf p.1.1.graph.numVertices p.1.2 v == p.2 &&
                (p.1.1.graph.reachFrom v).getD u false))
        (encPair (encPair encMinMax encBits) encUnary) encUnary :=
      countPWithInput (range.comp (by fun_prop)) hnotdom
    exact allWithInput (range.comp hk'_u)
      (binary_le' (unary_to_binary.comp hundom) (by fun_prop))
  exact bool_and' hdag (ite hcond hthen helse)

/-- `CG Min-Max Dissatisfaction` belongs to `NP`. -/
theorem minMaxProblem_mem_NP : MinMaxProblem ∈ NP encMinMax :=
  ⟨Polynomial.X ^ 2, minMaxVerifier, computableInPolyTime_minMaxVerifier,
    isVerifier_minMaxVerifier⟩

/-- `CG Min-Max Dissatisfaction` for any fixed `k` belongs to `NP`. -/
theorem minMaxFixedK_mem_NP (k : ℕ) : MinMaxFixedK k ∈ NP encMinMax := by
  have hguard : ComputableInPolyTime
      (fun x : MinMaxInstance × List Bool => (x.1.numAgents == k) && minMaxVerifier x)
      (encPair encMinMax encBits) encBool :=
    bool_and' (beq (by fun_prop) (const k)) computableInPolyTime_minMaxVerifier
  have hvis := isVerifier_minMaxVerifier.guard
    (c := fun inst : MinMaxInstance => inst.numAgents == k)
  refine ⟨Polynomial.X ^ 2, _, hguard, ?_⟩
  simpa [MinMaxFixedK] using hvis

/-- The restricted `CG Min-Max Dissatisfaction` problem (no path of length 2, in-degree ≤ 2)
belongs to `NP`. -/
theorem minMaxRestricted_mem_NP (k : ℕ) : MinMaxRestricted k ∈ NP encMinMax := by
  let c : MinMaxInstance → Bool := fun inst =>
    (inst.numAgents == k) && inst.graph.hasNoPathLen2Bool && inst.graph.maxInDegLeBool 2
  have hc : ComputableInPolyTime c encMinMax encBool :=
    bool_and'
      (bool_and' (beq (by fun_prop) (const k))
        (computableInPolyTime_hasNoPathLen2Bool.comp (by fun_prop)))
      ((computableInPolyTime_maxInDegLeBool 2).comp (by fun_prop))
  have hguard : ComputableInPolyTime
      (fun x : MinMaxInstance × List Bool => c x.1 && minMaxVerifier x)
      (encPair encMinMax encBits) encBool :=
    bool_and' (hc.comp (fst _ _)) computableInPolyTime_minMaxVerifier
  have hvis := isVerifier_minMaxVerifier.guard (c := c)
  refine ⟨Polynomial.X ^ 2, _, hguard, ?_⟩
  have heq : {a : MinMaxInstance | c a = true ∧ a ∈ MinMaxProblem} = MinMaxRestricted k := by
    ext a
    simp [c, MinMaxRestricted, a.graph.hasNoPathLen2Bool_eq_true_iff,
      a.graph.maxInDegLeBool_eq_true_iff, and_assoc]
  rwa [heq] at hvis

/-! ### Tower-Padding Lemma for Fixed-Parameter Tractability -/

/-- Iterated base-2 exponentiation: `tower 0 n = n`, `tower (r + 1) n = 2 ^ tower r n`. -/
def tower : ℕ → ℕ → ℕ
  | 0, n => n
  | r + 1, n => 2 ^ tower r n

/-- Base case of `tower`. -/
theorem tower_zero (n : ℕ) : tower 0 n = n := by rfl

/-- Step case of `tower`. -/
theorem tower_succ (r n : ℕ) : tower (r + 1) n = 2 ^ tower r n := by rfl

theorem tower_mono (r : ℕ) : Monotone (tower r) := by
  induction r with
  | zero => exact fun _ _ h => h
  | succ r ih => exact fun _ _ h => Nat.pow_le_pow_right (by omega) (ih h)

private theorem computableInFPTTime_padStep {α : Type} (encA : α ↪ List Bool) :
    ComputableInFPTTime (fun p : α × ℕ => (p.1, 2 ^ p.2))
      (encPair encA encUnary) (encPair encA encUnary) Prod.snd := by
  have hf : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => (q.1.1, q.2))
      (encPair (encPair encA encUnary) encUnary) (encPair encA encUnary) :=
    ((fst encA encUnary).comp (fst _ _)).prod (snd _ _)
  obtain ⟨C, D, h⟩ := hf.exists_computableInO_pad (snd encA encUnary)
  exact h.computableInFPTTime (F := fun n => C * 2 ^ (D * n)) (c := D)

/-- **Tower-padding theorem for `FPT`**: if `ν ≤ μ` is computable in unary in polynomial time and
`Ψ (a, N)` decides `a ∈ A` in polynomial time when `N = tower r (ν a)` is supplied in unary, then
`A ∈ FPT encA μ`. -/
theorem mem_FPT_of_tower_pad {α : Type} {encA : α ↪ List Bool} {A : Set α} {μ ν : α → ℕ}
    (r : ℕ) {Ψ : α × ℕ → Bool}
    (hΨ : ComputableInPolyTime Ψ (encPair encA encUnary) encBool)
    (hν : ComputableInPolyTime ν encA encUnary)
    (hνμ : ∀ a, ν a ≤ μ a)
    (hA : ∀ a, a ∈ A ↔ Ψ (a, tower r (ν a)) = true) :
    A ∈ FPT encA μ := by
  -- Prove by induction on `r` that `a ↦ (a, tower r (ν a))` is `ComputableInFPTTime` w.r.t. `μ`.
  have hpad : ∀ m : ℕ,
      ComputableInFPTTime (fun a : α => (a, tower m (ν a)))
        encA (encPair encA encUnary) μ := by
    intro m
    induction m with
    | zero =>
      exact (ComputableInPolyTime.id'.prod hν).computableInFPTTime μ
    | succ m ih =>
      exact (computableInFPTTime_padStep encA).comp ih (h := tower m)
        (fun a => tower_mono m (hνμ a))
  refine mem_FPT_iff_computableInFPTTime.mpr ⟨fun a => Ψ (a, tower r (ν a)), ?_, hA⟩
  exact (hΨ.computableInFPTTime Prod.snd).comp (hpad r) (h := tower r)
    (fun a => tower_mono r (hνμ a))

end Papers.arxiv_2312_01804
