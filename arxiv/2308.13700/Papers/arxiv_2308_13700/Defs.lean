module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniruddha Sen, Kenneth Goodenough, Don
   Towsley, "Multipartite Entanglement Distribution in Quantum Networks using Subgraph
   Complementations", arXiv:2308.13700, https://arxiv.org/abs/2308.13700, DOI:
   https://doi.org/10.22331/q-2025-11-17-1911. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import PaperLib.Combinatorics.StructuralDecomposition.CutRank

import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases

/-!
# Core Definitions for Graph-State Distribution via Subgraph Complementations

Core definitions and foundational API for *Multipartite Entanglement Distribution in Quantum
Networks using Subgraph Complementations* (`arXiv:2308.13700`, Sections 2 and 4).

## Main definitions

- `subgraphCompl`, `localCompl`, `toggleEdge`: subgraph complementation (`SC`), local
  complementation (`LC`), and edge toggling (`CZ` graph action) on `SimpleGraph V`.
- `scSystemGraph`, `IsSCSystem`, `scNumber`: subgraph complementation systems and the subgraph
  complementation number $\mathbb{c}_2(G)$ (`main.tex:144`).
- `singleSCTime`, `avgSubsetSize`, `totalSCTime`: linear single-operation and total distribution
  time model (`main.tex:155-169`).
- `plusState`, `czGate`, `graphPhase`, `graphState`: quantum graph state $|G\rangle$ on
  `EuclideanSpace ℂ (V → Bool)` (`main.tex:86-88`).
- `bipartiteMatrix`, `reducedDensityMatrix`, `schmidtNumber`, `schmidtRank`, `avgCutRank`,
  `avgSchmidtRank`: bipartite entanglement measures via `Cslib.Quantum.partialTraceRight`,
  `Cslib.Quantum.pureState`, and `SimpleGraph.cutRank` (`main.tex:215-228`).
-/

public section

namespace Papers.arxiv_2308_13700

section GraphOps

variable {V W : Type*}

/-- Subgraph complementation ($SC$) of a simple graph `G` on a vertex subset `S ⊆ V`: toggles
every edge between distinct vertices in `S` and leaves all other adjacencies unchanged
(`main.tex:92`). -/
def subgraphCompl (G : SimpleGraph V) (S : Set V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (G.Adj u v ↔ ¬ (u ∈ S ∧ v ∈ S))
  symm := ⟨fun u v ⟨hne, h⟩ ↦ by
    refine ⟨hne.symm, ?_⟩
    rw [SimpleGraph.adj_comm, and_comm]
    exact h⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization of `subgraphCompl`. -/
theorem subgraphCompl_adj (G : SimpleGraph V) (S : Set V) (u v : V) :
    (subgraphCompl G S).Adj u v ↔ u ≠ v ∧ (G.Adj u v ↔ ¬ (u ∈ S ∧ v ∈ S)) := by
  unfold subgraphCompl; rfl

/-- Inside `S`, distinct vertices flip adjacency under `subgraphCompl G S`. -/
theorem subgraphCompl_adj_of_mem {G : SimpleGraph V} {S : Set V} {u v : V}
    (hne : u ≠ v) (hu : u ∈ S) (hv : v ∈ S) :
    (subgraphCompl G S).Adj u v ↔ ¬ G.Adj u v := by
  simp [subgraphCompl_adj, hne, hu, hv]

/-- If at least one endpoint lies outside `S`, adjacency is preserved by `subgraphCompl G S`. -/
theorem subgraphCompl_adj_of_not_mem {G : SimpleGraph V} {S : Set V} {u v : V}
    (h : u ∉ S ∨ v ∉ S) :
    (subgraphCompl G S).Adj u v ↔ G.Adj u v := by
  have hnot : ¬ (u ∈ S ∧ v ∈ S) := by rcases h with hu | hv <;> tauto
  simp only [subgraphCompl_adj, hnot, not_false_eq_true, iff_true, and_iff_right_iff_imp]
  exact fun hadj ↦ hadj.ne

/-- Subgraph complementation on the empty set is the identity. -/
@[simp]
theorem subgraphCompl_empty (G : SimpleGraph V) : subgraphCompl G ∅ = G := by
  ext u v
  exact subgraphCompl_adj_of_not_mem (Or.inl (Set.notMem_empty u))

/-- Subgraph complementation on a singleton set is the identity. -/
@[simp]
theorem subgraphCompl_singleton (G : SimpleGraph V) (a : V) : subgraphCompl G {a} = G := by
  ext u v
  by_cases huv : u = v
  · subst huv; simp
  · apply subgraphCompl_adj_of_not_mem
    by_cases hu : u = a
    · right; intro hv; exact huv (hu.trans hv.symm)
    · left; exact hu

/-- Subgraph complementation is an involution (`main.tex:92`). -/
@[simp]
theorem subgraphCompl_subgraphCompl (G : SimpleGraph V) (S : Set V) :
    subgraphCompl (subgraphCompl G S) S = G := by
  ext u v
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hmem : u ∈ S ∧ v ∈ S
    · simp [subgraphCompl_adj, huv, hmem]
    · simp [subgraphCompl_adj, huv, hmem]

/-- Subgraph complementations commute (`main.tex:94`). -/
theorem subgraphCompl_comm (G : SimpleGraph V) (S T : Set V) :
    subgraphCompl (subgraphCompl G S) T = subgraphCompl (subgraphCompl G T) S := by
  ext u v
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hS : u ∈ S ∧ v ∈ S <;> by_cases hT : u ∈ T ∧ v ∈ T <;>
      simp [subgraphCompl_adj, huv, hS, hT]

/-- Complementing the full vertex set yields the graph complement `Gᶜ`. -/
@[simp]
theorem subgraphCompl_univ (G : SimpleGraph V) : subgraphCompl G Set.univ = Gᶜ := by
  ext u v
  simp [subgraphCompl_adj, SimpleGraph.compl_adj]

/-- Complementing the full vertex set on the empty graph yields the complete graph `⊤`. -/
theorem subgraphCompl_bot_univ : subgraphCompl (⊥ : SimpleGraph V) Set.univ = ⊤ := by
  ext u v
  simp

/-- Subgraph complementation is equivariant under vertex bijections `Equiv.simpleGraph`. -/
theorem map_subgraphCompl_equiv (e : V ≃ W) (G : SimpleGraph V) (S : Set V) :
    e.simpleGraph (subgraphCompl G S) = subgraphCompl (e.simpleGraph G) (e '' S) := by
  ext u v
  simp only [Equiv.simpleGraph, Equiv.coe_fn_mk, SimpleGraph.comap_adj, subgraphCompl_adj]
  have hne : (e.symm u ≠ e.symm v) ↔ (u ≠ v) := by
    constructor
    · intro h heq; exact h (congrArg e.symm heq)
    · intro h heq; exact h (e.symm.injective heq)
  have hu : e.symm u ∈ S ↔ u ∈ e '' S := by simp
  have hv : e.symm v ∈ S ↔ v ∈ e '' S := by simp
  rw [hne, hu, hv]

/-- Local complementation ($LC$) at a vertex `v` is subgraph complementation on the open
neighborhood `G.neighborSet v` (`main.tex:90, 94`). -/
def localCompl (G : SimpleGraph V) (v : V) : SimpleGraph V :=
  subgraphCompl G (G.neighborSet v)

/-- Local complementation at `v` equals subgraph complementation on `G.neighborSet v`
(`main.tex:94`). -/
theorem localCompl_eq_subgraphCompl_neighborSet (G : SimpleGraph V) (v : V) :
    localCompl G v = subgraphCompl G (G.neighborSet v) := by
  unfold localCompl; rfl

/-- Adjacency characterization of `localCompl`. -/
theorem localCompl_adj (G : SimpleGraph V) (v x y : V) :
    (localCompl G v).Adj x y ↔ x ≠ y ∧ (G.Adj x y ↔ ¬ (G.Adj v x ∧ G.Adj v y)) := by
  rw [localCompl_eq_subgraphCompl_neighborSet, subgraphCompl_adj]
  rfl

/-- Local complementation at `v` preserves all edges incident to `v`. -/
@[simp]
theorem localCompl_adj_self (G : SimpleGraph V) (v u : V) :
    (localCompl G v).Adj v u ↔ G.Adj v u := by
  rw [localCompl_eq_subgraphCompl_neighborSet]
  exact subgraphCompl_adj_of_not_mem (Or.inl G.notMem_neighborSet_self)

/-- Local complementation at `v` preserves the neighborhood of `v`. -/
@[simp]
theorem localCompl_neighborSet (G : SimpleGraph V) (v : V) :
    (localCompl G v).neighborSet v = G.neighborSet v := by
  ext u; exact localCompl_adj_self G v u

/-- Local complementation at `v` is an involution. -/
@[simp]
theorem localCompl_localCompl (G : SimpleGraph V) (v : V) :
    localCompl (localCompl G v) v = G := by
  rw [localCompl_eq_subgraphCompl_neighborSet, localCompl_neighborSet,
    localCompl_eq_subgraphCompl_neighborSet, subgraphCompl_subgraphCompl]

/-- Edge toggling (`CZ` graph action) between vertices `a` and `b`: complements the 2-vertex
subset `{a, b}` (`main.tex:88, 90`). -/
def toggleEdge (G : SimpleGraph V) (a b : V) : SimpleGraph V :=
  subgraphCompl G {a, b}

/-- Adjacency characterization of `toggleEdge`. -/
theorem toggleEdge_adj (G : SimpleGraph V) (a b u v : V) :
    (toggleEdge G a b).Adj u v ↔
      u ≠ v ∧ (G.Adj u v ↔ ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a))) := by
  unfold toggleEdge
  simp only [subgraphCompl_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  by_cases huv : u = v
  · simp [huv]
  · simp only [huv, ne_eq, not_false_eq_true, true_and]
    have hmem : ((u = a ∨ u = b) ∧ (v = a ∨ v = b)) ↔ ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) := by
      constructor
      · rintro ⟨rfl | rfl, rfl | rfl⟩
        · exact (huv rfl).elim
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact (huv rfl).elim
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> tauto
    rw [hmem]

/-- `toggleEdge` is symmetric in its two vertices (`CZ_{ab} = CZ_{ba}`, `main.tex:88`). -/
theorem toggleEdge_symm (G : SimpleGraph V) (a b : V) :
    toggleEdge G a b = toggleEdge G b a := by
  unfold toggleEdge
  simp [Set.pair_comm]

/-- Toggling an edge twice is the identity (`CZ^2 = I`, `main.tex:88`). -/
@[simp]
theorem toggleEdge_toggleEdge (G : SimpleGraph V) (a b : V) :
    toggleEdge (toggleEdge G a b) a b = G := by
  unfold toggleEdge
  exact subgraphCompl_subgraphCompl G {a, b}

/-- Toggling a vertex with itself is the identity. -/
@[simp]
theorem toggleEdge_self (G : SimpleGraph V) (a : V) : toggleEdge G a a = G := by
  unfold toggleEdge
  simp

/-- Edge toggle operations commute (`main.tex:88`). -/
theorem toggleEdge_comm (G : SimpleGraph V) (a b c d : V) :
    toggleEdge (toggleEdge G a b) c d = toggleEdge (toggleEdge G c d) a b := by
  unfold toggleEdge
  exact subgraphCompl_comm G {a, b} {c, d}

/-- Toggling `{a, b}` with `a ≠ b` flips adjacency between `a` and `b`. -/
theorem toggleEdge_adj_self {G : SimpleGraph V} {a b : V} (hab : a ≠ b) :
    (toggleEdge G a b).Adj a b ↔ ¬ G.Adj a b := by
  unfold toggleEdge
  exact subgraphCompl_adj_of_mem hab (Set.mem_insert a {b}) (Set.mem_insert_of_mem a rfl)

/-- Toggling `{a, b}` leaves adjacency unchanged on any pair other than `{a, b}`. -/
theorem toggleEdge_adj_of_ne {G : SimpleGraph V} {a b u v : V}
    (h1 : ¬ (u = a ∧ v = b)) (h2 : ¬ (u = b ∧ v = a)) :
    (toggleEdge G a b).Adj u v ↔ G.Adj u v := by
  simp only [toggleEdge_adj, h1, h2, or_self, not_false_eq_true, iff_true,
    and_iff_right_iff_imp]
  exact fun h ↦ h.ne

end GraphOps

section SCSystems

variable {V W : Type*}

/-- The simple graph obtained by applying subgraph complementations on every subset `A ∈ S`
starting from the empty graph `⊥` (`main.tex:144`). -/
noncomputable def scSystemGraph (S : Finset (Finset V)) : SimpleGraph V where
  Adj u v := by
    classical
    exact u ≠ v ∧ Odd (S.filter fun A ↦ u ∈ A ∧ v ∈ A).card
  symm := ⟨fun u v h ↦ by
    classical
    rcases h with ⟨hne, hodd⟩
    refine ⟨hne.symm, ?_⟩
    simpa only [and_comm] using hodd⟩
  loopless := ⟨fun _ h ↦ by classical exact h.1 rfl⟩

/-- Adjacency characterization of `scSystemGraph`. -/
theorem scSystemGraph_adj (S : Finset (Finset V)) (u v : V)
    [DecidablePred fun A : Finset V ↦ u ∈ A ∧ v ∈ A] :
    (scSystemGraph S).Adj u v ↔ u ≠ v ∧ Odd (S.filter fun A ↦ u ∈ A ∧ v ∈ A).card := by
  classical
  unfold scSystemGraph
  dsimp only
  congr!

/-- The empty subgraph complementation system produces the empty graph `⊥`. -/
@[simp]
theorem scSystemGraph_empty : scSystemGraph (∅ : Finset (Finset V)) = ⊥ := by
  classical
  ext u v
  simp [scSystemGraph_adj]

/-- Inserting a fresh subset `A ∉ S` into `S` applies `subgraphCompl` on `A`. -/
theorem scSystemGraph_insert [DecidableEq V] {S : Finset (Finset V)} {A : Finset V} (hA : A ∉ S) :
    scSystemGraph (insert A S) = subgraphCompl (scSystemGraph S) (A : Set V) := by
  classical
  ext u v
  simp only [scSystemGraph_adj, subgraphCompl_adj, Finset.mem_coe]
  by_cases huv : u = v
  · simp [huv]
  · simp only [huv, ne_eq, not_false_eq_true, true_and]
    rw [Finset.filter_insert]
    by_cases hmem : u ∈ A ∧ v ∈ A
    · have hnot : A ∉ S.filter fun B ↦ u ∈ B ∧ v ∈ B := fun h ↦ hA (Finset.mem_filter.mp h).1
      simp only [hmem, and_self, ↓reduceIte, Finset.card_insert_of_notMem hnot, Nat.odd_add_one,
        not_true_eq_false, iff_false]
    · simp only [hmem, ↓reduceIte, not_false_eq_true, iff_true]

/-- A singleton system `{A}` produces `subgraphCompl ⊥ A`. -/
@[simp]
theorem scSystemGraph_singleton (A : Finset V) :
    scSystemGraph ({A} : Finset (Finset V)) = subgraphCompl ⊥ (A : Set V) := by
  classical
  simpa using scSystemGraph_insert (S := ∅) (A := A) (Finset.notMem_empty A)

/-- Applying `subgraphCompl` along any duplicate-free list `L` produces `scSystemGraph L.toFinset`.
-/
theorem foldl_subgraphCompl_eq_scSystemGraph [DecidableEq V] (L : List (Finset V)) (hL : L.Nodup) :
    L.foldl (fun G (A : Finset V) ↦ subgraphCompl G (SetLike.coe A)) ⊥ =
      scSystemGraph L.toFinset := by
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton L A ih =>
    rw [List.nodup_append] at hL
    obtain ⟨hLn, _, hdisj⟩ := hL
    have hA : A ∉ L.toFinset := by
      intro hmem
      exact hdisj A (List.mem_toFinset.mp hmem) A (by simp) rfl
    have hset : (L ++ [A]).toFinset = insert A L.toFinset := by
      ext B; simp
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih hLn, hset, scSystemGraph_insert hA]

/-- Over `ZMod 2`, the off-diagonal `(u, v)` entry of `(scSystemGraph S).adjMatrix (ZMod 2)` is
the binary inner product `∑ A ∈ S, 1_A(u) * 1_A(v)`. -/
theorem scSystemGraph_adjMatrix_zmod2 [DecidableEq V] (S : Finset (Finset V))
    [DecidableRel (scSystemGraph S).Adj] {u v : V} (huv : u ≠ v) :
    (scSystemGraph S).adjMatrix (ZMod 2) u v =
      ∑ A ∈ S, (if u ∈ A then (1 : ZMod 2) else 0) * (if v ∈ A then 1 else 0) := by
  classical
  have hsum :
      (∑ A ∈ S, (if u ∈ A then (1 : ZMod 2) else 0) * (if v ∈ A then 1 else 0)) =
        ((S.filter fun A ↦ u ∈ A ∧ v ∈ A).card : ZMod 2) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    by_cases hu : u ∈ A <;> by_cases hv : v ∈ A <;> simp [hu, hv]
  rw [hsum, SimpleGraph.adjMatrix_apply]
  have hadj_iff : (scSystemGraph S).Adj u v ↔ Odd (S.filter fun A ↦ u ∈ A ∧ v ∈ A).card := by
    rw [scSystemGraph_adj]
    simp [huv]
  have hparity : (((S.filter fun A ↦ u ∈ A ∧ v ∈ A).card : ZMod 2) = 1) ↔
      Odd (S.filter fun A ↦ u ∈ A ∧ v ∈ A).card := by
    rw [ZMod.natCast_eq_iff]
    constructor
    · rintro ⟨k, hk⟩
      have hv1 : (1 : ZMod 2).val = 1 := rfl
      rw [hv1] at hk
      exact ⟨k, by omega⟩
    · rintro ⟨k, hk⟩
      have hv1 : (1 : ZMod 2).val = 1 := rfl
      exact ⟨k, by rw [hv1]; omega⟩
  by_cases hodd : Odd (S.filter fun A ↦ u ∈ A ∧ v ∈ A).card
  · have hadj : (scSystemGraph S).Adj u v := hadj_iff.mpr hodd
    simp only [hadj, ↓reduceIte]
    exact (hparity.mpr hodd).symm
  · have hnadj : ¬ (scSystemGraph S).Adj u v := fun h ↦ hodd (hadj_iff.mp h)
    simp only [hnadj, ↓reduceIte]
    have hne1 : ((S.filter fun A ↦ u ∈ A ∧ v ∈ A).card : ZMod 2) ≠ 1 := fun h ↦
      hodd (hparity.mp h)
    generalize hval : ((S.filter fun A ↦ u ∈ A ∧ v ∈ A).card : ZMod 2) = c at hne1 ⊢
    fin_cases c
    · rfl
    · exact (hne1 rfl).elim

/-- Predicate stating that `S : Finset (Finset V)` is a subgraph complementation system for `G`
(`main.tex:144`). -/
def IsSCSystem (G : SimpleGraph V) (S : Finset (Finset V)) : Prop :=
  scSystemGraph S = G

/-- Characterization of `IsSCSystem`. -/
theorem isSCSystem_iff {G : SimpleGraph V} {S : Finset (Finset V)} :
    IsSCSystem G S ↔ scSystemGraph S = G := by
  unfold IsSCSystem; rfl

/-- Every finite simple graph admits a subgraph complementation system (for example, one 2-vertex
subset per edge, `main.tex:144`). -/
theorem exists_isSCSystem [Finite V] (G : SimpleGraph V) :
    ∃ S : Finset (Finset V), IsSCSystem G S := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let toPair : Sym2 V → Finset V := fun e ↦
    Sym2.lift ⟨fun a b ↦ {a, b}, fun a b ↦ Finset.pair_comm a b⟩ e
  have hmem_toPair : ∀ (a b x : V), x ∈ toPair s(a, b) ↔ x = a ∨ x = b := by
    intro a b x
    simp [toPair]
  refine ⟨G.edgeFinset.image toPair, ?_⟩
  ext u v
  rw [scSystemGraph_adj]
  by_cases huv : u = v
  · subst huv; simp
  · simp only [huv, ne_eq, not_false_eq_true, true_and]
    have hfilt : (G.edgeFinset.image toPair).filter (fun A ↦ u ∈ A ∧ v ∈ A) =
        if G.Adj u v then {{u, v}} else ∅ := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_image, SimpleGraph.mem_edgeFinset]
      by_cases hadj : G.Adj u v
      · simp only [hadj, ↓reduceIte, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨e, _, rfl⟩, hu, hv⟩
          induction e using Sym2.ind with
          | _ a b =>
            have hu' : u = a ∨ u = b := (hmem_toPair a b u).mp hu
            have hv' : v = a ∨ v = b := (hmem_toPair a b v).mp hv
            change ({a, b} : Finset V) = {u, v}
            rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
            · exact (huv rfl).elim
            · rfl
            · exact Finset.pair_comm v u
            · exact (huv rfl).elim
        · rintro rfl
          refine ⟨⟨s(u, v), hadj, rfl⟩, by simp, by simp⟩
      · simp only [hadj, ↓reduceIte, Finset.notMem_empty, iff_false, not_and]
        rintro ⟨e, he, rfl⟩ hu hv
        induction e using Sym2.ind with
        | _ a b =>
          have hu' : u = a ∨ u = b := (hmem_toPair a b u).mp hu
          have hv' : v = a ∨ v = b := (hmem_toPair a b v).mp hv
          rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
          · exact huv rfl
          · exact hadj he
          · exact hadj he.symm
          · exact huv rfl
    rw [hfilt]
    split_ifs with hadj <;> simp [hadj]

/-- The subgraph complementation number $\mathbb{c}_2(G)$: minimum cardinality of a subgraph
complementation system for `G` (`main.tex:144`). -/
noncomputable def scNumber (G : SimpleGraph V) : ℕ :=
  sInf { d : ℕ | ∃ S : Finset (Finset V), IsSCSystem G S ∧ S.card = d }

/-- Every subgraph complementation system gives an upper bound on `scNumber G`. -/
theorem scNumber_le_card {G : SimpleGraph V} {S : Finset (Finset V)}
    (hS : IsSCSystem G S) : scNumber G ≤ S.card :=
  Nat.sInf_le ⟨S, hS, rfl⟩

/-- Every finite simple graph admits a minimum-cardinality subgraph complementation system. -/
theorem exists_isSCSystem_card_eq [Finite V] (G : SimpleGraph V) :
    ∃ S : Finset (Finset V), IsSCSystem G S ∧ S.card = scNumber G := by
  have := Fintype.ofFinite V
  obtain ⟨S₀, hS₀⟩ := exists_isSCSystem G
  exact Nat.sInf_mem (s := { d : ℕ | ∃ S : Finset (Finset V), IsSCSystem G S ∧ S.card = d })
    ⟨S₀.card, S₀, hS₀, rfl⟩

/-- Lower-bound characterization of `scNumber G`. -/
theorem le_scNumber_iff [Finite V] {G : SimpleGraph V} {d : ℕ} :
    d ≤ scNumber G ↔ ∀ S : Finset (Finset V), IsSCSystem G S → d ≤ S.card := by
  constructor
  · intro hd S hS; exact hd.trans (scNumber_le_card hS)
  · intro h
    obtain ⟨S, hS, hcard⟩ := exists_isSCSystem_card_eq G
    rw [← hcard]
    exact h S hS

/-- `scNumber G = 0` iff `G` has no edges (`G = ⊥`). -/
theorem scNumber_eq_zero_iff [Finite V] {G : SimpleGraph V} :
    scNumber G = 0 ↔ G = ⊥ := by
  constructor
  · intro h0
    obtain ⟨S, hS, hcard⟩ := exists_isSCSystem_card_eq G
    rw [h0, Finset.card_eq_zero] at hcard
    subst hcard
    rw [← hS, scSystemGraph_empty]
  · rintro rfl
    exact Nat.eq_zero_of_le_zero (scNumber_le_card (S := ∅) scSystemGraph_empty)

/-- The edgeless graph has subgraph complementation number `0`. -/
@[simp]
theorem scNumber_bot : scNumber (⊥ : SimpleGraph V) = 0 :=
  Nat.eq_zero_of_le_zero (scNumber_le_card (S := ∅) scSystemGraph_empty)

/-- Applying one subgraph complementation changes `scNumber` by at most `1`. -/
theorem scNumber_subgraphCompl_le [Finite V] (G : SimpleGraph V) (A : Finset V) :
    scNumber (subgraphCompl G (A : Set V)) ≤ scNumber G + 1 := by
  classical
  obtain ⟨S, hS, hcard⟩ := exists_isSCSystem_card_eq G
  by_cases hA : A ∈ S
  · have hsys : IsSCSystem (subgraphCompl G (A : Set V)) (S.erase A) := by
      unfold IsSCSystem
      have h1 := scSystemGraph_insert (S := S.erase A) (A := A) (Finset.notMem_erase A S)
      rw [Finset.insert_erase hA, hS] at h1
      have h2 := congrArg (fun H ↦ subgraphCompl H (A : Set V)) h1
      simpa using h2.symm
    calc scNumber (subgraphCompl G (A : Set V)) ≤ (S.erase A).card := scNumber_le_card hsys
      _ ≤ S.card := Finset.card_erase_le
      _ ≤ scNumber G + 1 := by omega
  · have hsys : IsSCSystem (subgraphCompl G (A : Set V)) (insert A S) := by
      unfold IsSCSystem
      rw [scSystemGraph_insert hA, hS]
    calc scNumber (subgraphCompl G (A : Set V)) ≤ (insert A S).card := scNumber_le_card hsys
      _ = S.card + 1 := Finset.card_insert_of_notMem hA
      _ = scNumber G + 1 := by rw [hcard]

/-- Subgraph complementation systems transport along graph isomorphisms. -/
theorem isSCSystem_map_iso [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {S : Finset (Finset V)} (hS : IsSCSystem G S) :
    IsSCSystem H (S.image fun A ↦ A.image e) := by
  classical
  ext u v
  rw [scSystemGraph_adj]
  have huv_iff : (u ≠ v) ↔ (e.symm u ≠ e.symm v) := by
    constructor <;> intro h h'
    · exact h (by simpa using congrArg e h')
    · exact h (congrArg e.symm h')
  have hbij :
      ((S.image fun A ↦ A.image e).filter fun B ↦ u ∈ B ∧ v ∈ B).card =
        (S.filter fun A ↦ e.symm u ∈ A ∧ e.symm v ∈ A).card := by
    refine Finset.card_bij (fun B _ ↦ B.image e.symm) ?_ ?_ ?_
    · intro B hB
      simp only [Finset.mem_filter, Finset.mem_image] at hB ⊢
      obtain ⟨⟨A, hAS, rfl⟩, hu, hv⟩ := hB
      have himg : (A.image e).image e.symm = A := by
        ext x; simp [e.symm_apply_apply]
      rw [himg]
      refine ⟨hAS, ?_, ?_⟩
      · rcases Finset.mem_image.mp hu with ⟨x, hx, hxe⟩
        simpa [← hxe] using hx
      · rcases Finset.mem_image.mp hv with ⟨y, hy, hye⟩
        simpa [← hye] using hy
    · intro B₁ _ B₂ _ h
      ext x
      have hx := Finset.ext_iff.mp h (e.symm x)
      simp only [Finset.mem_image] at hx
      constructor
      · intro h1
        obtain ⟨y, hy, hyx⟩ := hx.mp ⟨x, h1, rfl⟩
        exact e.symm.injective hyx ▸ hy
      · intro h2
        obtain ⟨y, hy, hyx⟩ := hx.mpr ⟨x, h2, rfl⟩
        exact e.symm.injective hyx ▸ hy
    · intro A hA
      simp only [Finset.mem_filter] at hA
      refine ⟨A.image e, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_image]
        exact ⟨⟨A, hA.1, rfl⟩, ⟨e.symm u, hA.2.1, e.apply_symm_apply u⟩,
          ⟨e.symm v, hA.2.2, e.apply_symm_apply v⟩⟩
      · ext x; simp [e.symm_apply_apply]
  rw [hbij, huv_iff, ← scSystemGraph_adj S (e.symm u) (e.symm v), hS]
  simpa using e.symm.map_rel_iff (a := u) (b := v)

/-- `scNumber` is an isomorphism invariant of finite simple graphs. -/
theorem scNumber_iso_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : scNumber G = scNumber H := by
  classical
  apply le_antisymm
  · obtain ⟨S, hS, hcard⟩ := exists_isSCSystem_card_eq H
    calc scNumber G ≤ (S.image fun A ↦ A.image e.symm).card :=
          scNumber_le_card (isSCSystem_map_iso e.symm hS)
      _ ≤ S.card := Finset.card_image_le
      _ = scNumber H := hcard
  · obtain ⟨S, hS, hcard⟩ := exists_isSCSystem_card_eq G
    calc scNumber H ≤ (S.image fun A ↦ A.image e).card :=
          scNumber_le_card (isSCSystem_map_iso e hS)
      _ ≤ S.card := Finset.card_image_le
      _ = scNumber G := hcard

end SCSystems

section TimeModel

variable {V : Type*}

/-- Linear single-operation time $t(k) = \gamma k$ for a subgraph complementation on $k$ vertices
(`main.tex:155`). -/
def singleSCTime (γ k : ℝ) : ℝ :=
  γ * k

/-- Average subset size $\overline{k} = \frac{1}{d} \sum_{i=1}^d k_i$ of a subgraph
complementation system `S` (`main.tex:158`). -/
noncomputable def avgSubsetSize (S : Finset (Finset V)) : ℝ :=
  (∑ A ∈ S, (A.card : ℝ)) / (S.card : ℝ)

/-- Total distribution time $T(G, \mathcal{SC}_{sys}) = \sum_{i=1}^d t(k_i)$ for a subgraph
complementation system `S` (`main.tex:163`). -/
noncomputable def totalSCTime (γ : ℝ) (S : Finset (Finset V)) : ℝ :=
  ∑ A ∈ S, singleSCTime γ (A.card : ℝ)

/-- `singleSCTime` evaluation. -/
theorem singleSCTime_eq (γ k : ℝ) : singleSCTime γ k = γ * k := by
  unfold singleSCTime; rfl

/-- `totalSCTime` factors out the linear constant `γ`. -/
theorem totalSCTime_eq_mul_sum (γ : ℝ) (S : Finset (Finset V)) :
    totalSCTime γ S = γ * ∑ A ∈ S, (A.card : ℝ) := by
  simp only [totalSCTime, singleSCTime_eq, Finset.mul_sum]

/-- `avgSubsetSize` evaluation. -/
theorem avgSubsetSize_eq (S : Finset (Finset V)) :
    avgSubsetSize S = (∑ A ∈ S, (A.card : ℝ)) / (S.card : ℝ) := by
  unfold avgSubsetSize; rfl

end TimeModel

section QuantumGraphStates

variable {V : Type*}

/-- The uniform product state $|+\rangle^{\otimes V} \in (\mathbb{C}^2)^{\otimes V}$
(`main.tex:87`). -/
noncomputable def plusState (V : Type*) [Fintype V] : EuclideanSpace ℂ (V → Bool) :=
  WithLp.toLp 2 fun _ ↦ (((Real.sqrt 2 : ℝ)⁻¹ ^ Fintype.card V : ℝ) : ℂ)

/-- Entry formula for `plusState`. -/
theorem plusState_apply [Fintype V] (x : V → Bool) :
    (plusState V).ofLp x = (((Real.sqrt 2 : ℝ)⁻¹ ^ Fintype.card V : ℝ) : ℂ) := by
  unfold plusState; rfl

/-- The controlled-$Z$ gate $CZ_{uv}$ acting on `EuclideanSpace ℂ (V → Bool)` (`main.tex:87-88`).
When `u = v`, it acts as the identity matrix. -/
noncomputable def czGate (u v : V) : Matrix (V → Bool) (V → Bool) ℂ := by
  classical
  exact Matrix.diagonal fun x ↦ if u ≠ v ∧ x u = true ∧ x v = true then (-1 : ℂ) else 1

/-- Entry formula for `czGate`. -/
theorem czGate_apply [DecidableEq (V → Bool)] [DecidableEq V] (u v : V) (x y : V → Bool) :
    czGate u v x y = if x = y then (if u ≠ v ∧ x u = true ∧ x v = true then -1 else 1) else 0 := by
  classical
  simp only [czGate, Matrix.diagonal_apply]
  split_ifs <;> rfl

/-- Diagonal matrix representation of `czGate`. -/
theorem czGate_eq_diagonal [DecidableEq (V → Bool)] [DecidableEq V] (u v : V) :
    czGate u v =
      Matrix.diagonal fun x ↦ if u ≠ v ∧ x u = true ∧ x v = true then (-1 : ℂ) else 1 := by
  classical
  ext x y
  rw [czGate_apply, Matrix.diagonal_apply]

/-- Diagonal sign phase $(-1)^{|\{e \in E(G) : \forall v \in e,\, x_v = 1\}|}$ of a graph state
$|G\rangle$ on computational basis string `x : V → Bool`. -/
noncomputable def graphPhase [Fintype V] (G : SimpleGraph V) (x : V → Bool) : ℂ := by
  classical
  exact (-1 : ℂ) ^ (G.edgeFinset.filter fun e ↦ ∀ v ∈ e, x v = true).card

/-- Explicit cardinality formula for `graphPhase`. -/
theorem graphPhase_eq [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool)
    [DecidablePred fun e : Sym2 V ↦ ∀ v ∈ e, x v = true] :
    graphPhase G x = (-1 : ℂ) ^ (G.edgeFinset.filter fun e ↦ ∀ v ∈ e, x v = true).card := by
  classical
  unfold graphPhase
  congr!

/-- The quantum graph state $|G\rangle = \prod_{\{a,b\} \in E(G)} CZ_{ab} |+\rangle^{\otimes |V|}$
(`main.tex:87`). -/
noncomputable def graphState [Fintype V] (G : SimpleGraph V) : EuclideanSpace ℂ (V → Bool) :=
  WithLp.toLp 2 fun x ↦ graphPhase G x * (plusState V).ofLp x

/-- Amplitude formula for `graphState G`. -/
theorem graphState_apply [Fintype V] (G : SimpleGraph V) (x : V → Bool) :
    (graphState G).ofLp x =
      graphPhase G x * (((Real.sqrt 2 : ℝ)⁻¹ ^ Fintype.card V : ℝ) : ℂ) := by
  unfold graphState; simp [plusState_apply]

/-- Combine a bitstring on `X` and a bitstring on `Xᶜ` into a bitstring on `V`. -/
noncomputable def combineBipartite (X : Set V) (x : X → Bool) (y : ↥Xᶜ → Bool) : V → Bool := by
  classical
  exact fun v ↦ if hv : v ∈ X then x ⟨v, hv⟩ else y ⟨v, hv⟩

/-- Value of `combineBipartite` on an element of `X`. -/
theorem combineBipartite_of_mem (X : Set V) (x : X → Bool) (y : ↥Xᶜ → Bool) {v : V} (hv : v ∈ X) :
    combineBipartite X x y v = x ⟨v, hv⟩ := by
  classical
  unfold combineBipartite
  simp [hv]

/-- Value of `combineBipartite` on an element of `Xᶜ`. -/
theorem combineBipartite_of_notMem (X : Set V) (x : X → Bool) (y : ↥Xᶜ → Bool)
    {v : V} (hv : v ∉ X) :
    combineBipartite X x y v = y ⟨v, hv⟩ := by
  classical
  unfold combineBipartite
  simp [hv]

/-- Canonical equivalence `(V → Bool) ≃ (X → Bool) × (↥Xᶜ → Bool)` for a bipartition `(X, Xᶜ)`. -/
noncomputable def bipartiteEquiv (X : Set V) : (V → Bool) ≃ (X → Bool) × (↥Xᶜ → Bool) where
  toFun z := (fun a ↦ z a.1, fun b ↦ z b.1)
  invFun p := combineBipartite X p.1 p.2
  left_inv z := by
    funext v
    by_cases hv : v ∈ X
    · exact combineBipartite_of_mem X _ _ hv
    · exact combineBipartite_of_notMem X _ _ hv
  right_inv p := by
    rcases p with ⟨x, y⟩
    ext a
    · exact combineBipartite_of_mem X x y a.2
    · exact combineBipartite_of_notMem X x y a.2

/-- The bipartite amplitude matrix $M_{x,y} = \langle x, y | \psi \rangle$ of a state `ψ` across
the bipartition `(X, V \ X)`. -/
noncomputable def bipartiteMatrix (ψ : EuclideanSpace ℂ (V → Bool)) (X : Set V) :
    Matrix (X → Bool) (↥Xᶜ → Bool) ℂ :=
  Matrix.of fun x y ↦ ψ.ofLp (combineBipartite X x y)

/-- Entry formula for `bipartiteMatrix`. -/
theorem bipartiteMatrix_apply (ψ : EuclideanSpace ℂ (V → Bool)) (X : Set V)
    (x : X → Bool) (y : ↥Xᶜ → Bool) :
    bipartiteMatrix ψ X x y = ψ.ofLp (combineBipartite X x y) := by
  unfold bipartiteMatrix; rfl

/-- The reduced density matrix $\rho_X = \mathrm{Tr}_{V \setminus X}(|\psi\rangle\langle\psi|)$
on subsystem `X`, constructed directly via `Cslib.Quantum.partialTraceRight` and
`Cslib.Quantum.pureState`. -/
noncomputable def reducedDensityMatrix [Fintype V] (ψ : EuclideanSpace ℂ (V → Bool)) (X : Set V) :
    Matrix (X → Bool) (X → Bool) ℂ := by
  classical
  exact Cslib.Quantum.partialTraceRight
    (Cslib.Quantum.pureState
      (WithLp.toLp 2 fun p : (X → Bool) × (↥Xᶜ → Bool) ↦ bipartiteMatrix ψ X p.1 p.2))

/-- The reduced density matrix equals `M * Mᴴ`, where `M = bipartiteMatrix ψ X`. -/
theorem reducedDensityMatrix_eq_mul_conjTranspose [Fintype V] [DecidableEq V]
    (ψ : EuclideanSpace ℂ (V → Bool)) (X : Set V) [DecidablePred (· ∈ X)] :
    reducedDensityMatrix ψ X =
      bipartiteMatrix ψ X * (bipartiteMatrix ψ X).conjTranspose := by
  classical
  ext x x'
  simp only [reducedDensityMatrix, Cslib.Quantum.partialTraceRight_apply,
    Cslib.Quantum.pureState_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  congr!

/-- The Schmidt number (number of nonzero Schmidt coefficients) of a pure state `ψ` across
bipartition `(X, V \ X)`, defined as the rank of its bipartite amplitude matrix (`main.tex:215`).
-/
noncomputable def schmidtNumber [Fintype V] (ψ : EuclideanSpace ℂ (V → Bool)) (X : Set V) : ℕ := by
  classical
  exact (bipartiteMatrix ψ X).rank

/-- The Schmidt-rank entanglement measure $r_\psi(X) = \log_2(\text{Schmidt number})$ (in bits,
following Hein–Eisert–Briegel 2004 and Dahlberg–Helsen–Wehner 2018; `main.tex:215, 225`). -/
noncomputable def schmidtRank [Fintype V] (ψ : EuclideanSpace ℂ (V → Bool)) (X : Set V) : ℕ :=
  Nat.log 2 (schmidtNumber ψ X)

/-- Evaluation of `schmidtRank`. -/
theorem schmidtRank_eq [Fintype V] (ψ : EuclideanSpace ℂ (V → Bool)) (X : Set V) :
    schmidtRank ψ X = Nat.log 2 (schmidtNumber ψ X) := by
  unfold schmidtRank; rfl

/-- Evaluation of `schmidtNumber`. -/
theorem schmidtNumber_eq [Fintype V] [DecidableEq V] (ψ : EuclideanSpace ℂ (V → Bool)) (X : Set V)
    [DecidablePred (· ∈ X)] :
    schmidtNumber ψ X = (bipartiteMatrix ψ X).rank := by
  classical
  unfold schmidtNumber
  congr!

/-- Expected binary cut-rank $\mathbb{E}\rho(G)$ over a uniformly chosen random subset
`X ⊆ V` (`main.tex:222`). -/
noncomputable def avgCutRank [Fintype V] (G : SimpleGraph V) : ℝ :=
  (∑ X : Finset V, (G.cutRank (X : Set V) : ℝ)) / (2 : ℝ) ^ Fintype.card V

/-- Evaluation of `avgCutRank`. -/
theorem avgCutRank_eq [Fintype V] (G : SimpleGraph V) :
    avgCutRank G = (∑ X : Finset V, (G.cutRank (X : Set V) : ℝ)) / (2 : ℝ) ^ Fintype.card V := by
  unfold avgCutRank; rfl

/-- Average Schmidt-rank $\mathbb{E}_r(G)$ over a uniformly chosen random subset `X ⊆ V`
(`main.tex:215, 227`). -/
noncomputable def avgSchmidtRank [Fintype V] (G : SimpleGraph V) : ℝ :=
  (∑ X : Finset V, (schmidtRank (graphState G) (X : Set V) : ℝ)) / (2 : ℝ) ^ Fintype.card V

/-- Evaluation of `avgSchmidtRank`. -/
theorem avgSchmidtRank_eq [Fintype V] (G : SimpleGraph V) :
    avgSchmidtRank G =
      (∑ X : Finset V, (schmidtRank (graphState G) (X : Set V) : ℝ)) /
        (2 : ℝ) ^ Fintype.card V := by
  unfold avgSchmidtRank; rfl

end QuantumGraphStates

end Papers.arxiv_2308_13700
