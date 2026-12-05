module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eytan Singher, Shachar Itzhaky, "Colored
   E-Graph: Equality Reasoning with Conditions", arXiv:2305.19203,
   https://arxiv.org/abs/2305.19203. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19203.TermCongruence
public import Papers.arxiv_2305_19203.PartitionOps
public import CslibFrontier.DataStructure.DisjointSet.UnionFind

/-!
# Standard E-Graphs, Congruence Closure Rebuilding, and E-Matching

This module formalizes the background e-graph data structure and operations from Section 2 of
Eytan Singher and Shachar Itzhaky, *Colored E-Graph: Equality Reasoning with Conditions*
(`arXiv:2305.19203`, `main.tex`, lines 225–312).

E-class equivalence relations over `Fin n` reuse `Cslib.DataStructure.DisjointSet.Partition n`
from `CslibFrontier.DataStructure.DisjointSet.Spec`, and concrete union-find forest realizations
connect to `Cslib.DataStructure.DisjointSet.UnionFind` with its `O(log n)` per-operation step
bounds. Terms and patterns reuse `FirstOrder.Language.Term` from `Mathlib.ModelTheory.Syntax`.

## Main definitions

* `Papers.arxiv_2305_19203.ENode` and `Papers.arxiv_2305_19203.EGraph`: e-nodes `f(c₁,…,cᵣ)`,
  e-graphs with e-class partition and e-class map, derived `parents` and canonical `hashconsLookup`.
* `Papers.arxiv_2305_19203.EGraph.Represents`, `TermEquiv`, `IsCongruent`, `IsCanonical`:
  denotational term-representation semantics and congruence/canonicalization invariants.
* `Papers.arxiv_2305_19203.EGraph.union`, `rebuildStep`, `rebuildIter`, `rebuild`,
  `rebuildDepth`, `canonize`, `addFreshENode`, `insertENode`, `insertTerm`, `Matches`: standard
  e-graph operations.
* `Papers.arxiv_2305_19203.UnionFindEGraph`: concrete union-find realization via
  `Cslib.DataStructure.DisjointSet.UnionFind`.

## Main results

* `Papers.arxiv_2305_19203.EGraph.represents_unique_of_isCongruent`,
  `termEquiv_trans_of_isCongruent`, `termEquiv_congr_of_isCongruent`: congruence-closed e-graphs
  represent a genuine congruence relation on their represented terms.
* `Papers.arxiv_2305_19203.EGraph.rebuild_isCongruent`, `rebuild_minimal`, `rebuild_idempotent`,
  `rebuildDepth_le_of_partitionLe`: `rebuild` computes the exact least congruent coarsening in at
  most `numComponents` passes, with monotone rebuild depth.
* `Papers.arxiv_2305_19203.EGraph.addFreshENode_rebuild_conservative` and
  `insertTerm_sound`: insertion represents the inserted term conservatively without equating
  distinct pre-existing e-classes.
* `Papers.arxiv_2305_19203.EGraph.matches_sound` and `matches_complete`: soundness and
  completeness of top-down e-matching (including nonlinear patterns with repeated metavariables).
* `Papers.arxiv_2305_19203.unionFindEGraph_union_correct`: concrete union-find e-graph operations
  preserve `UnionFind.Rep` with the `CslibFrontier` logarithmic step bound.
-/

public section

namespace Papers.arxiv_2305_19203

open FirstOrder FirstOrder.Language
open Cslib.DataStructure Cslib.DataStructure.DisjointSet

universe u v w

/-! ### E-nodes -/

section ENodeAPI

/-- An e-node over signature `L` with child e-class identifiers in `Id`: a function symbol
`f^{(r)} ∈ Σ[L]` applied to `r` child e-class IDs (`main.tex:253`). -/
structure ENode (L : Language.{u, v}) (Id : Type w) where
  /-- Arity of the function symbol. -/
  arity : ℕ
  /-- Function symbol of arity `arity` in signature `L`. -/
  func : L.Functions arity
  /-- Child e-class identifiers. -/
  children : Fin arity → Id

namespace ENode

variable {L : Language.{u, v}} {Id₁ Id₂ Id₃ : Type*}

/-- Decidable equality on `ENode L Id` when `Id` and all function symbol sets have decidable
equality. -/
instance instDecidableEq [DecidableEq Id₁] [∀ r, DecidableEq (L.Functions r)] :
    DecidableEq (ENode L Id₁) := fun a b ↦ by
  cases a with
  | mk r₁ f₁ c₁ =>
    cases b with
    | mk r₂ f₂ c₂ =>
      by_cases hr : r₁ = r₂
      · subst hr
        exact decidable_of_iff (f₁ = f₂ ∧ ∀ i, c₁ i = c₂ i) <| by
          simp [ENode.mk.injEq, funext_iff]
      · exact isFalse (by simp [hr])

/-- Map child e-class identifiers of an e-node along `g : Id₁ → Id₂`. -/
@[expose]
def map (g : Id₁ → Id₂) (nd : ENode L Id₁) : ENode L Id₂ where
  arity := nd.arity
  func := nd.func
  children i := g (nd.children i)

@[simp]
theorem map_id (nd : ENode L Id₁) : nd.map id = nd :=
  rfl

@[simp]
theorem map_map (g : Id₁ → Id₂) (h : Id₂ → Id₃) (nd : ENode L Id₁) :
    (nd.map g).map h = nd.map (h ∘ g) :=
  rfl

/-- Canonicalize an e-node under partition `p` by replacing each child ID with its canonical
representative `partitionRep p` (`main.tex:254-256`). -/
def canon {n : ℕ} (p : Partition n) (nd : ENode L (Fin n)) : ENode L (Fin n) :=
  nd.map (partitionRep p)

/-- An e-node is canonical under `p` iff all its child IDs are canonical representatives
(`main.tex:254-256`). -/
def IsCanonical {n : ℕ} (p : Partition n) (nd : ENode L (Fin n)) : Prop :=
  nd.canon p = nd

/-- Characterization of `ENode.IsCanonical`. -/
theorem isCanonical_iff {n : ℕ} {p : Partition n} {nd : ENode L (Fin n)} :
    nd.IsCanonical p ↔ nd.canon p = nd :=
  Iff.rfl

/-- An e-node `ENode.mk r f cs` is canonical under `p` iff every child is its own `p`-rep. -/
theorem isCanonical_mk_iff {n r : ℕ} {p : Partition n} {f : L.Functions r} {cs : Fin r → Fin n} :
    (ENode.mk r f cs).IsCanonical p ↔ ∀ i, partitionRep p (cs i) = cs i := by
  simp only [IsCanonical, canon, map, ENode.mk.injEq, heq_eq_eq, true_and, funext_iff]

/-- Canonicalization is idempotent. -/
@[simp]
theorem canon_idem {n : ℕ} (p : Partition n) (nd : ENode L (Fin n)) :
    (nd.canon p).canon p = nd.canon p := by
  simp only [canon, map_map]
  cases nd
  simp only [map, Function.comp_apply, partitionRep_idem]

/-- `nd.canon p` is always canonical under `p`. -/
theorem isCanonical_canon {n : ℕ} (p : Partition n) (nd : ENode L (Fin n)) :
    (nd.canon p).IsCanonical p :=
  canon_idem p nd

/-- Two e-nodes with the same arity and function symbol have equal canonicalizations iff their
children are pointwise `p`-equivalent. -/
theorem canon_mk_eq_iff {n r : ℕ} (p : Partition n) (f : L.Functions r)
    (cs₁ cs₂ : Fin r → Fin n) :
    (ENode.mk r f cs₁).canon p = (ENode.mk r f cs₂).canon p ↔
      ∀ i, p.rel (cs₁ i) (cs₂ i) = true := by
  simp only [canon, map, ENode.mk.injEq, heq_eq_eq, true_and, funext_iff, partitionRep_eq_iff]

/-- If `q` coarsens `p`, then `p`-congruent e-nodes remain `q`-congruent. -/
theorem canon_eq_of_partitionLe {n : ℕ} {p q : Partition n} (hpq : PartitionLe p q)
    {nd₁ nd₂ : ENode L (Fin n)} (h : nd₁.canon p = nd₂.canon p) :
    nd₁.canon q = nd₂.canon q := by
  rcases nd₁ with ⟨r₁, f₁, c₁⟩
  rcases nd₂ with ⟨r₂, f₂, c₂⟩
  simp only [canon, map, ENode.mk.injEq] at h ⊢
  rcases h with ⟨rfl, hf, hc⟩
  refine ⟨rfl, hf, ?_⟩
  simp only [heq_eq_eq, funext_iff, partitionRep_eq_iff] at hc ⊢
  intro i
  exact hpq.rel (hc i)

/-- Two e-nodes have equal `p`-canonicalizations iff they have equal arity and function symbol and
pointwise `p`-equivalent children. -/
theorem canon_eq_iff {n : ℕ} {p : Partition n} {nd₁ nd₂ : ENode L (Fin n)} :
    nd₁.canon p = nd₂.canon p ↔
      ∃ (h : nd₁.arity = nd₂.arity),
        HEq nd₁.func nd₂.func ∧
        ∀ i, p.rel (nd₁.children i) (nd₂.children (Fin.cast h i)) = true := by
  rcases nd₁ with ⟨r₁, f₁, c₁⟩
  rcases nd₂ with ⟨r₂, f₂, c₂⟩
  constructor
  · intro heq
    simp only [canon, map, ENode.mk.injEq] at heq
    rcases heq with ⟨rfl, hf, hc⟩
    refine ⟨rfl, hf, ?_⟩
    simp only [heq_eq_eq, funext_iff, partitionRep_eq_iff] at hc
    exact hc
  · rintro ⟨h, hf, hc⟩
    dsimp only at h hf hc
    subst h
    simp only [canon, map, ENode.mk.injEq, heq_eq_eq, true_and]
    refine ⟨eq_of_heq hf, ?_⟩
    funext i
    exact (partitionRep_eq_iff p _ _).mpr (hc i)

/-- Canonicalization commutes with `Fin.castSucc` across any conservative extension `q` of `p`. -/
theorem canon_map_castSucc_eq_iff {n : ℕ} {p : Partition n} {q : Partition (n + 1)}
    (hq : ∀ x y : Fin n, q.rel x.castSucc y.castSucc = p.rel x y)
    {nd₁ nd₂ : ENode L (Fin n)} :
    (nd₁.map Fin.castSucc).canon q = (nd₂.map Fin.castSucc).canon q ↔
      nd₁.canon p = nd₂.canon p := by
  rw [canon_eq_iff, canon_eq_iff]
  simp only [map, hq]

end ENode

end ENodeAPI

/-! ### Standard E-Graphs -/

section EGraphAPI

/-- A standard e-graph over signature `L` with `n` e-class identifiers (`main.tex:248-265`):
a union-find partition `partition` on `Fin n` together with the e-class map `nodes`. -/
@[ext]
structure EGraph (L : Language.{u, v}) (n : ℕ) where
  /-- Equivalence relation on e-class IDs (union-find component). -/
  partition : Partition n
  /-- E-class map: finite set of e-nodes contained in each e-class ID. -/
  nodes : Fin n → Finset (ENode L (Fin n))

namespace EGraph

variable {L : Language.{u, v}} {n : ℕ}

/-- Derived parent map (`main.tex:264`): all e-classes containing an e-node having `e` as one of
its children. -/
def parents (G : EGraph L n) (e : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun p ↦ ∃ nd ∈ G.nodes p, ∃ i : Fin nd.arity, nd.children i = e

/-- Membership characterization of `EGraph.parents`. -/
theorem mem_parents_iff (G : EGraph L n) (e p : Fin n) :
    p ∈ G.parents e ↔ ∃ nd ∈ G.nodes p, ∃ i : Fin nd.arity, nd.children i = e := by
  simp only [parents, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Canonical hash-cons lookup (`main.tex:253-256, 285-289`): finds the canonical representative
of an e-class containing an e-node congruent to `nd`, if one exists. -/
def hashconsLookup [∀ r, DecidableEq (L.Functions r)]
    (G : EGraph L n) (nd : ENode L (Fin n)) : Option (Fin n) :=
  ((List.finRange n).find? fun e ↦
    decide (∃ nd' ∈ G.nodes e, nd'.canon G.partition = nd.canon G.partition)).map
    (partitionRep G.partition)

/-- An e-graph is canonical iff every stored e-node is canonical under `G.partition`
(`main.tex:254-256`). -/
def IsCanonical (G : EGraph L n) : Prop :=
  ∀ e : Fin n, ∀ nd ∈ G.nodes e, nd.IsCanonical G.partition

/-- Characterization of `EGraph.IsCanonical`. -/
theorem isCanonical_iff {G : EGraph L n} :
    G.IsCanonical ↔ ∀ e : Fin n, ∀ nd ∈ G.nodes e, nd.IsCanonical G.partition :=
  Iff.rfl

/-- The congruence closure invariant (`main.tex:242, 295-298`): any two e-nodes with equivalent
children belong to equivalent e-classes. -/
def IsCongruent (G : EGraph L n) : Prop :=
  ∀ e₁ e₂ : Fin n, ∀ n₁ ∈ G.nodes e₁, ∀ n₂ ∈ G.nodes e₂,
    n₁.canon G.partition = n₂.canon G.partition → G.partition.rel e₁ e₂ = true

/-- Elimination rule for `EGraph.IsCongruent`. -/
theorem IsCongruent.rel {G : EGraph L n} (hcong : G.IsCongruent)
    {e₁ e₂ : Fin n} {n₁ n₂ : ENode L (Fin n)}
    (hn₁ : n₁ ∈ G.nodes e₁) (hn₂ : n₂ ∈ G.nodes e₂)
    (hcanon : n₁.canon G.partition = n₂.canon G.partition) :
    G.partition.rel e₁ e₂ = true :=
  hcong e₁ e₂ n₁ hn₁ n₂ hn₂ hcanon

/-- Introduction rule for `EGraph.IsCongruent`. -/
theorem isCongruent_intro {G : EGraph L n}
    (h : ∀ e₁ e₂ : Fin n, ∀ n₁ ∈ G.nodes e₁, ∀ n₂ ∈ G.nodes e₂,
      n₁.canon G.partition = n₂.canon G.partition → G.partition.rel e₁ e₂ = true) :
    G.IsCongruent :=
  h

/-- Soundness of `hashconsLookup`: if lookup returns `some r`, then some e-class `e` with
representative `r` contains an e-node `G.partition`-congruent to `nd`. -/
theorem hashconsLookup_eq_some_iff [∀ r, DecidableEq (L.Functions r)]
    (G : EGraph L n) (nd : ENode L (Fin n)) (r : Fin n) :
    G.hashconsLookup nd = some r →
      ∃ e : Fin n, (∃ nd' ∈ G.nodes e, nd'.canon G.partition = nd.canon G.partition) ∧
        r = partitionRep G.partition e := by
  intro h
  simp only [hashconsLookup, Option.map_eq_some_iff] at h
  rcases h with ⟨e, hfind, rfl⟩
  have hsat := List.find?_some hfind
  simp only [decide_eq_true_eq] at hsat
  exact ⟨e, hsat, rfl⟩

/-- Completeness of `hashconsLookup`: if any e-class contains an e-node congruent to `nd`, lookup
succeeds, and under `G.IsCongruent` it returns the unique canonical representative of that class. -/
theorem hashconsLookup_eq_some_of_mem [∀ r, DecidableEq (L.Functions r)]
    {G : EGraph L n} (hcong : G.IsCongruent) {e : Fin n} {nd nd' : ENode L (Fin n)}
    (hmem : nd' ∈ G.nodes e) (hcanon : nd'.canon G.partition = nd.canon G.partition) :
    G.hashconsLookup nd = some (partitionRep G.partition e) := by
  cases h : G.hashconsLookup nd with
  | none =>
    simp only [hashconsLookup, Option.map_eq_none_iff, List.find?_eq_none] at h
    have hfalse := h e (List.mem_finRange e)
    simp only [decide_eq_true_eq, not_exists, not_and] at hfalse
    exact absurd hcanon (hfalse nd' hmem)
  | some r =>
    obtain ⟨e', ⟨nd'', hmem'', hcanon''⟩, rfl⟩ := hashconsLookup_eq_some_iff G nd r h
    congr 1
    exact (partitionRep_eq_iff G.partition e' e).mpr
      (hcong e' e nd'' hmem'' nd' hmem (hcanon''.trans hcanon.symm))

/-- Term representation semantics (`main.tex:242, 264`): e-class `c` represents ground term `t`
iff some `G.partition`-equivalent e-class `c'` contains an e-node whose children recursively
represent the subterms of `t`. -/
inductive Represents (G : EGraph L n) : Fin n → L.Term Empty → Prop
  | func {c c' : Fin n} {r : ℕ} (f : L.Functions r) (cs : Fin r → Fin n)
      (ts : Fin r → L.Term Empty)
      (hrel : G.partition.rel c c' = true)
      (hmem : (ENode.mk r f cs) ∈ G.nodes c')
      (hargs : ∀ i, Represents G (cs i) (ts i)) :
      Represents G c (.func f ts)

/-- Representation is invariant across equivalent e-classes. -/
theorem represents_of_rel {G : EGraph L n} {c₁ c₂ : Fin n} {t : L.Term Empty}
    (hrel : G.partition.rel c₁ c₂ = true) (hrep : G.Represents c₂ t) :
    G.Represents c₁ t := by
  cases hrep with
  | func f cs ts hrel' hmem hargs =>
    exact Represents.func f cs ts (G.partition.trans hrel hrel') hmem hargs

/-- Representation is monotone in both the partition and the e-class node sets. -/
theorem represents_mono {G₁ G₂ : EGraph L n}
    (hpart : PartitionLe G₁.partition G₂.partition)
    (hnodes : ∀ e, G₁.nodes e ⊆ G₂.nodes e)
    {c : Fin n} {t : L.Term Empty} (hrep : G₁.Represents c t) :
    G₂.Represents c t := by
  induction hrep with
  | func f cs ts hrel hmem _ ih =>
    exact Represents.func f cs ts (hpart.rel hrel) (hnodes _ hmem) ih

/-- The set of ground terms represented in `G` (`main.tex:242`). -/
def RepresentedTerms (G : EGraph L n) : Set (L.Term Empty) :=
  { t | ∃ c : Fin n, G.Represents c t }

/-- Membership characterization of `RepresentedTerms`. -/
theorem mem_representedTerms_iff {G : EGraph L n} {t : L.Term Empty} :
    t ∈ G.RepresentedTerms ↔ ∃ c : Fin n, G.Represents c t :=
  Iff.rfl

/-- Term equivalence represented by `G`: two ground terms are equivalent iff they are represented
in a common e-class (`main.tex:242`). -/
def TermEquiv (G : EGraph L n) (t₁ t₂ : L.Term Empty) : Prop :=
  ∃ c : Fin n, G.Represents c t₁ ∧ G.Represents c t₂

/-- Characterization of `TermEquiv`. -/
theorem termEquiv_iff {G : EGraph L n} {t₁ t₂ : L.Term Empty} :
    G.TermEquiv t₁ t₂ ↔ ∃ c : Fin n, G.Represents c t₁ ∧ G.Represents c t₂ :=
  Iff.rfl

/-- Symmetry of `TermEquiv`. -/
theorem termEquiv_symm {G : EGraph L n} {t₁ t₂ : L.Term Empty} (h : G.TermEquiv t₁ t₂) :
    G.TermEquiv t₂ t₁ :=
  let ⟨c, h₁, h₂⟩ := h; ⟨c, h₂, h₁⟩

/-- Reflexivity of `TermEquiv` on represented terms. -/
theorem termEquiv_refl_of_mem {G : EGraph L n} {t : L.Term Empty}
    (ht : t ∈ G.RepresentedTerms) : G.TermEquiv t t :=
  let ⟨c, hc⟩ := ht; ⟨c, hc, hc⟩

/-- Uniqueness of representation modulo `G.partition` under `G.IsCongruent`: if a congruence-closed
e-graph represents the same term `t` in two e-classes `c₁` and `c₂`, then `c₁` and `c₂` are
equivalent (`main.tex:242, 295-298`). -/
theorem represents_unique_of_isCongruent {G : EGraph L n} (hcong : G.IsCongruent)
    {c₁ c₂ : Fin n} {t : L.Term Empty}
    (h₁ : G.Represents c₁ t) (h₂ : G.Represents c₂ t) :
    G.partition.rel c₁ c₂ = true := by
  induction t generalizing c₁ c₂ with
  | var e => exact Empty.elim e
  | func f ts ih =>
    cases h₁ with
    | func _ cs₁ _ hrel₁ hmem₁ hargs₁ =>
      cases h₂ with
      | func _ cs₂ _ hrel₂ hmem₂ hargs₂ =>
        have hcanon :
            (ENode.mk _ f cs₁).canon G.partition = (ENode.mk _ f cs₂).canon G.partition :=
          (ENode.canon_mk_eq_iff G.partition f cs₁ cs₂).mpr fun i ↦
            ih i (hargs₁ i) (hargs₂ i)
        have hmid := hcong _ _ _ hmem₁ _ hmem₂ hcanon
        exact G.partition.trans hrel₁ (G.partition.trans hmid (G.partition.symm hrel₂))

/-- In a congruence-closed e-graph, `TermEquiv` is transitive. -/
theorem termEquiv_trans_of_isCongruent {G : EGraph L n} (hcong : G.IsCongruent)
    {t₁ t₂ t₃ : L.Term Empty} (h₁₂ : G.TermEquiv t₁ t₂) (h₂₃ : G.TermEquiv t₂ t₃) :
    G.TermEquiv t₁ t₃ := by
  rcases h₁₂ with ⟨c₁, ht₁, ht₂⟩
  rcases h₂₃ with ⟨c₂, ht₂', ht₃⟩
  have hrel := represents_unique_of_isCongruent hcong ht₂ ht₂'
  exact ⟨c₁, ht₁, represents_of_rel hrel ht₃⟩

/-- In a congruence-closed e-graph, `TermEquiv` satisfies congruence on represented compound terms
(`main.tex:242`). -/
theorem termEquiv_congr_of_isCongruent {G : EGraph L n} (hcong : G.IsCongruent)
    {r : ℕ} (f : L.Functions r) {ts ss : Fin r → L.Term Empty}
    (hargs : ∀ i, G.TermEquiv (ts i) (ss i))
    (ht : (.func f ts : L.Term Empty) ∈ G.RepresentedTerms)
    (hs : (.func f ss : L.Term Empty) ∈ G.RepresentedTerms) :
    G.TermEquiv (.func f ts) (.func f ss) := by
  rcases ht with ⟨c₁, hrep₁⟩
  rcases hs with ⟨c₂, hrep₂⟩
  cases hrep₁ with
  | func _ cs₁ _ hrel₁ hmem₁ hargs₁ =>
    cases hrep₂ with
    | func _ cs₂ _ hrel₂ hmem₂ hargs₂ =>
      have hcanon :
          (ENode.mk r f cs₁).canon G.partition = (ENode.mk r f cs₂).canon G.partition := by
        refine (ENode.canon_mk_eq_iff G.partition f cs₁ cs₂).mpr fun i ↦ ?_
        rcases hargs i with ⟨ci, hti, hsi⟩
        have h₁ := represents_unique_of_isCongruent hcong (hargs₁ i) hti
        have h₂ := represents_unique_of_isCongruent hcong hsi (hargs₂ i)
        exact G.partition.trans h₁ h₂
      have hmid := hcong _ _ _ hmem₁ _ hmem₂ hcanon
      have hc₁₂ := G.partition.trans hrel₁ (G.partition.trans hmid (G.partition.symm hrel₂))
      exact ⟨c₁, Represents.func f cs₁ ts hrel₁ hmem₁ hargs₁,
        represents_of_rel hc₁₂ (Represents.func f cs₂ ss hrel₂ hmem₂ hargs₂)⟩

/-- Canonicalize all e-nodes stored in `G` under `G.partition` (`main.tex:254-256`). -/
def canonize [∀ r, DecidableEq (L.Functions r)] (G : EGraph L n) : EGraph L n where
  partition := G.partition
  nodes e := (G.nodes e).image (ENode.canon G.partition)

/-- `G.canonize` satisfies the canonicalization invariant. -/
theorem canonize_isCanonical [∀ r, DecidableEq (L.Functions r)] (G : EGraph L n) :
    G.canonize.IsCanonical := by
  intro e nd hmem
  rcases Finset.mem_image.mp hmem with ⟨nd₀, _, rfl⟩
  exact ENode.isCanonical_canon G.partition nd₀

/-- Canonicalizing e-nodes preserves `IsCongruent`. -/
theorem canonize_isCongruent_iff [∀ r, DecidableEq (L.Functions r)] (G : EGraph L n) :
    G.canonize.IsCongruent ↔ G.IsCongruent := by
  constructor
  · intro h e₁ e₂ n₁ hn₁ n₂ hn₂ heq
    exact h e₁ e₂ (n₁.canon G.partition) (Finset.mem_image_of_mem _ hn₁)
      (n₂.canon G.partition) (Finset.mem_image_of_mem _ hn₂)
      (by simpa only [canonize, ENode.canon_idem] using heq)
  · intro h e₁ e₂ n₁ hn₁ n₂ hn₂ heq
    rcases Finset.mem_image.mp hn₁ with ⟨m₁, hm₁, rfl⟩
    rcases Finset.mem_image.mp hn₂ with ⟨m₂, hm₂, rfl⟩
    exact h e₁ e₂ m₁ hm₁ m₂ hm₂ (by simpa only [canonize, ENode.canon_idem] using heq)

/-- Canonicalizing e-nodes preserves term representation in every e-class. -/
theorem canonize_represents_iff [∀ r, DecidableEq (L.Functions r)]
    (G : EGraph L n) (c : Fin n) (t : L.Term Empty) :
    G.canonize.Represents c t ↔ G.Represents c t := by
  constructor
  · intro h
    induction h with
    | func f cs ts hrel hmem _ ih =>
      rcases Finset.mem_image.mp hmem with ⟨nd₀, hnd₀, heq⟩
      rcases nd₀ with ⟨r₀, f₀, cs₀⟩
      simp only [ENode.canon, ENode.map, ENode.mk.injEq] at heq
      rcases heq with ⟨rfl, hf, hcs⟩
      have hf' : f₀ = f := eq_of_heq hf
      subst f₀
      have hcs' : (fun i ↦ partitionRep G.partition (cs₀ i)) = cs := eq_of_heq hcs
      subst cs
      refine Represents.func f cs₀ ts hrel hnd₀ fun i ↦ ?_
      exact represents_of_rel (rel_partitionRep G.partition (cs₀ i)) (ih i)
  · intro h
    induction h with
    | func f cs ts hrel hmem _ ih =>
      have hmem' : ENode.mk _ f (fun i ↦ partitionRep G.partition (cs i)) ∈ G.canonize.nodes _ :=
        Finset.mem_image.mpr ⟨ENode.mk _ f cs, hmem, rfl⟩
      refine Represents.func f _ ts hrel hmem' fun i ↦ ?_
      exact represents_of_rel (partitionRep_rel G.partition (cs i)) (ih i)

/-- E-graph union operation (`main.tex:292-293`): merge e-classes `x` and `y` in `G.partition`. -/
def union (G : EGraph L n) (x y : Fin n) : EGraph L n where
  partition := G.partition.merge x y
  nodes := G.nodes

@[simp]
theorem union_partition (G : EGraph L n) (x y : Fin n) :
    (G.union x y).partition = G.partition.merge x y := by
  rfl

@[simp]
theorem union_nodes (G : EGraph L n) (x y : Fin n) :
    (G.union x y).nodes = G.nodes := by
  rfl

/-- Merging two e-classes preserves all represented terms. -/
theorem union_represents_mono (G : EGraph L n) (x y c : Fin n) (t : L.Term Empty)
    (h : G.Represents c t) : (G.union x y).Represents c t :=
  represents_mono (G₁ := G) (G₂ := G.union x y)
    (by rw [union_partition]; exact partitionLe_merge G.partition x y)
    (fun _ ↦ by rw [union_nodes]) h

/-- After `G.union x y`, any terms represented by `x` and `y` become term-equivalent. -/
theorem union_termEquiv_of_represents (G : EGraph L n) {x y : Fin n} {t₁ t₂ : L.Term Empty}
    (h₁ : G.Represents x t₁) (h₂ : G.Represents y t₂) :
    (G.union x y).TermEquiv t₁ t₂ := by
  refine ⟨x, union_represents_mono G x y x t₁ h₁, ?_⟩
  have hxy : (G.union x y).partition.rel x y = true :=
    Partition.rel_merge_eq_true.mpr (.inr (.inl ⟨G.partition.refl x, G.partition.refl y⟩))
  exact represents_of_rel hxy (union_represents_mono G x y y t₂ h₂)

/-! ### Rebuilding (Congruence Closure) -/

/-- Colliding e-class pairs detected in a single congruence-closure pass: all `(e₁, e₂)` holding
two e-nodes with identical `G.partition`-canonicalization (`main.tex:295-298`). -/
def collidingPairs [∀ r, DecidableEq (L.Functions r)] (G : EGraph L n) : List (Fin n × Fin n) :=
  ((List.finRange n).flatMap fun e₁ ↦ (List.finRange n).map fun e₂ ↦ (e₁, e₂)).filter fun uv ↦
    decide (∃ n₁ ∈ G.nodes uv.1, ∃ n₂ ∈ G.nodes uv.2,
      n₁.canon G.partition = n₂.canon G.partition)

theorem mem_collidingPairs_iff [∀ r, DecidableEq (L.Functions r)]
    (G : EGraph L n) (e₁ e₂ : Fin n) :
    (e₁, e₂) ∈ G.collidingPairs ↔
      ∃ n₁ ∈ G.nodes e₁, ∃ n₂ ∈ G.nodes e₂, n₁.canon G.partition = n₂.canon G.partition := by
  simp only [collidingPairs, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_finRange,
    true_and, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · intro h
    exact ⟨⟨e₁, e₂, rfl, rfl⟩, h⟩

/-- One parallel congruence-closure pass (`main.tex:295-299`): merge all currently colliding
e-class pairs. -/
def rebuildStep [∀ r, DecidableEq (L.Functions r)] (G : EGraph L n) : EGraph L n where
  partition := mergePairs G.partition G.collidingPairs
  nodes := G.nodes

@[simp]
theorem rebuildStep_nodes [∀ r, DecidableEq (L.Functions r)] (G : EGraph L n) :
    G.rebuildStep.nodes = G.nodes := by
  rfl

/-- `rebuildStep` coarsens `G.partition`. -/
theorem partitionLe_rebuildStep [∀ r, DecidableEq (L.Functions r)] (G : EGraph L n) :
    PartitionLe G.partition G.rebuildStep.partition :=
  partitionLe_mergePairs G.partition G.collidingPairs

/-- Any two e-classes holding `G.partition`-congruent e-nodes become equivalent after one
`rebuildStep` pass. -/
theorem rebuildStep_rel_of_colliding [∀ r, DecidableEq (L.Functions r)]
    {G : EGraph L n} {e₁ e₂ : Fin n} {n₁ n₂ : ENode L (Fin n)}
    (hn₁ : n₁ ∈ G.nodes e₁) (hn₂ : n₂ ∈ G.nodes e₂)
    (hcanon : n₁.canon G.partition = n₂.canon G.partition) :
    G.rebuildStep.partition.rel e₁ e₂ = true :=
  mergePairs_rel_of_mem ((mem_collidingPairs_iff G e₁ e₂).mpr ⟨n₁, hn₁, n₂, hn₂, hcanon⟩)

/-- Upper-bound characterization of one `rebuildStep` pass: any coarsening `q` of `G.partition`
that merges all currently colliding pairs bounds `G.rebuildStep.partition`. -/
theorem rebuildStep_le_of_pairs [∀ r, DecidableEq (L.Functions r)]
    {G : EGraph L n} {q : Partition n}
    (hpq : PartitionLe G.partition q)
    (hcoll : ∀ e₁ e₂ : Fin n, ∀ n₁ ∈ G.nodes e₁, ∀ n₂ ∈ G.nodes e₂,
      n₁.canon G.partition = n₂.canon G.partition → q.rel e₁ e₂ = true) :
    PartitionLe G.rebuildStep.partition q := by
  refine mergePairs_le hpq ?_
  intro uv huv
  obtain ⟨n₁, hn₁, n₂, hn₂, hcanon⟩ := (mem_collidingPairs_iff G uv.1 uv.2).mp huv
  exact hcoll uv.1 uv.2 n₁ hn₁ n₂ hn₂ hcanon

/-- `rebuildStep` is bounded above by any congruent coarsening of `G.partition`. -/
theorem rebuildStep_le_of_isCongruent [∀ r, DecidableEq (L.Functions r)]
    {G : EGraph L n} {q : Partition n}
    (hpq : PartitionLe G.partition q) (hcong : (EGraph.mk q G.nodes).IsCongruent) :
    PartitionLe G.rebuildStep.partition q := by
  refine mergePairs_le hpq ?_
  intro uv huv
  obtain ⟨n₁, hn₁, n₂, hn₂, hcanon⟩ := (mem_collidingPairs_iff G uv.1 uv.2).mp huv
  exact hcong uv.1 uv.2 n₁ hn₁ n₂ hn₂ (ENode.canon_eq_of_partitionLe hpq hcanon)

/-- `rebuildStep` is monotone with respect to coarsening of the partition (and inclusion of nodes).
-/
theorem rebuildStep_mono [∀ r, DecidableEq (L.Functions r)]
    {G₁ G₂ : EGraph L n}
    (hpart : PartitionLe G₁.partition G₂.partition)
    (hnodes : ∀ e, G₁.nodes e ⊆ G₂.nodes e) :
    PartitionLe G₁.rebuildStep.partition G₂.rebuildStep.partition := by
  refine mergePairs_mono hpart ?_
  intro uv huv
  obtain ⟨n₁, hn₁, n₂, hn₂, hcanon⟩ := (mem_collidingPairs_iff G₁ uv.1 uv.2).mp huv
  exact (mem_collidingPairs_iff G₂ uv.1 uv.2).mpr
    ⟨n₁, hnodes _ hn₁, n₂, hnodes _ hn₂, ENode.canon_eq_of_partitionLe hpart hcanon⟩

/-- `G` is congruent iff `G.rebuildStep.partition = G.partition`. -/
theorem rebuildStep_partition_eq_self_iff [∀ r, DecidableEq (L.Functions r)] (G : EGraph L n) :
    G.rebuildStep.partition = G.partition ↔ G.IsCongruent := by
  constructor
  · intro hpart e₁ e₂ n₁ hn₁ n₂ hn₂ hcanon
    have hmem : (e₁, e₂) ∈ G.collidingPairs :=
      (mem_collidingPairs_iff G e₁ e₂).mpr ⟨n₁, hn₁, n₂, hn₂, hcanon⟩
    have hrel := mergePairs_rel_of_mem (p := G.partition) hmem
    exact hpart ▸ hrel
  · intro hcong
    exact partitionLe_antisymm
      (rebuildStep_le_of_isCongruent (partitionLe_refl G.partition) hcong)
      (partitionLe_rebuildStep G)

/-- `G` is congruent iff `G.rebuildStep = G`. -/
theorem rebuildStep_eq_self_iff [∀ r, DecidableEq (L.Functions r)] (G : EGraph L n) :
    G.rebuildStep = G ↔ G.IsCongruent := by
  constructor
  · intro heq
    exact (rebuildStep_partition_eq_self_iff G).mp (congrArg EGraph.partition heq)
  · intro hcong
    exact EGraph.ext ((rebuildStep_partition_eq_self_iff G).mpr hcong) rfl

/-- Iterating `rebuildStep` `k` times. -/
def rebuildIter [∀ r, DecidableEq (L.Functions r)] (G : EGraph L n) (k : ℕ) : EGraph L n :=
  Nat.iterate EGraph.rebuildStep k G

@[simp]
theorem rebuildIter_zero [∀ r, DecidableEq (L.Functions r)] (G : EGraph L n) :
    G.rebuildIter 0 = G := by
  rfl

@[simp]
theorem rebuildIter_succ [∀ r, DecidableEq (L.Functions r)] (G : EGraph L n) (k : ℕ) :
    G.rebuildIter (k + 1) = (G.rebuildIter k).rebuildStep :=
  Function.iterate_succ_apply' EGraph.rebuildStep k G

@[simp]
theorem rebuildIter_nodes [∀ r, DecidableEq (L.Functions r)] (G : EGraph L n) (k : ℕ) :
    (G.rebuildIter k).nodes = G.nodes := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [rebuildIter_succ, rebuildStep_nodes] using ih

/-- `rebuildIter` coarsens `G.partition`. -/
theorem partitionLe_rebuildIter [∀ r, DecidableEq (L.Functions r)] (G : EGraph L n) (k : ℕ) :
    PartitionLe G.partition (G.rebuildIter k).partition := by
  induction k with
  | zero => exact partitionLe_refl G.partition
  | succ k ih =>
    rw [rebuildIter_succ]
    exact partitionLe_trans ih (partitionLe_rebuildStep _)

/-- `rebuildIter` is monotone in the iteration count. -/
theorem rebuildIter_mono_steps [∀ r, DecidableEq (L.Functions r)]
    (G : EGraph L n) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    PartitionLe (G.rebuildIter k₁).partition (G.rebuildIter k₂).partition := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero => exact partitionLe_refl _
  | succ d ih =>
    rw [← Nat.add_assoc, rebuildIter_succ]
    exact partitionLe_trans ih (partitionLe_rebuildStep _)

/-- `rebuildIter` is monotone in the starting partition and e-node sets. -/
theorem rebuildIter_mono [∀ r, DecidableEq (L.Functions r)]
    {G₁ G₂ : EGraph L n}
    (hpart : PartitionLe G₁.partition G₂.partition)
    (hnodes : ∀ e, G₁.nodes e ⊆ G₂.nodes e) (k : ℕ) :
    PartitionLe (G₁.rebuildIter k).partition (G₂.rebuildIter k).partition := by
  induction k with
  | zero => exact hpart
  | succ k ih =>
    rw [rebuildIter_succ, rebuildIter_succ]
    refine rebuildStep_mono ih ?_
    intro e
    simpa only [rebuildIter_nodes] using hnodes e

/-- Once `G` is congruent, further `rebuildIter` steps leave it unchanged. -/
theorem rebuildIter_of_isCongruent [∀ r, DecidableEq (L.Functions r)]
    {G : EGraph L n} (hcong : G.IsCongruent) (k : ℕ) :
    G.rebuildIter k = G := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rebuildIter_succ, ih]
    exact (rebuildStep_eq_self_iff G).mpr hcong

/-- `rebuildIter` is bounded above by any congruent coarsening of `G.partition`. -/
theorem rebuildIter_le_of_isCongruent [∀ r, DecidableEq (L.Functions r)]
    {G : EGraph L n} {q : Partition n}
    (hpq : PartitionLe G.partition q) (hcong : (EGraph.mk q G.nodes).IsCongruent) (k : ℕ) :
    PartitionLe (G.rebuildIter k).partition q := by
  induction k with
  | zero => exact hpq
  | succ k ih =>
    rw [rebuildIter_succ]
    refine rebuildStep_le_of_isCongruent ih ?_
    simpa only [rebuildIter_nodes] using hcong

/-- Any `G` reaches congruence closure within at most `m` steps whenever `G.partition.numComponents
≤ m`. -/
theorem rebuildIter_isCongruent_of_le [∀ r, DecidableEq (L.Functions r)] :
    ∀ (m : ℕ) (G : EGraph L n), G.partition.numComponents ≤ m → (G.rebuildIter m).IsCongruent
  | 0, G, hm => by
    have hzero : G.partition.numComponents = 0 := Nat.eq_zero_of_le_zero hm
    intro e₁
    have hpos := G.partition.numComponents_pos (Nat.pos_of_ne_zero (Fin.pos e₁).ne')
    omega
  | m + 1, G, hm => by
    by_cases hcong : G.IsCongruent
    · rw [rebuildIter_of_isCongruent hcong]
      exact hcong
    · have hne : G.partition ≠ G.rebuildStep.partition := by
        intro heq
        exact hcong ((rebuildStep_partition_eq_self_iff G).mp heq.symm)
      have hlt : G.rebuildStep.partition.numComponents < G.partition.numComponents :=
        numComponents_lt_of_partitionLe_ne (partitionLe_rebuildStep G) hne
      have hiter : G.rebuildIter (m + 1) = G.rebuildStep.rebuildIter m :=
        Function.iterate_succ_apply EGraph.rebuildStep m G
      rw [hiter]
      exact rebuildIter_isCongruent_of_le m G.rebuildStep (by omega)

/-- Full congruence-closure rebuilding (`main.tex:295-302`): iterates `rebuildStep` to the exact
least congruent fixed point in at most `G.partition.numComponents` passes. -/
def rebuild [∀ r, DecidableEq (L.Functions r)] (G : EGraph L n) : EGraph L n :=
  G.rebuildIter G.partition.numComponents

@[simp]
theorem rebuild_nodes [∀ r, DecidableEq (L.Functions r)] (G : EGraph L n) :
    G.rebuild.nodes = G.nodes :=
  rebuildIter_nodes G G.partition.numComponents

/-- Rebuilding always restores the congruence invariant (`main.tex:295-298`). -/
theorem rebuild_isCongruent [∀ r, DecidableEq (L.Functions r)] (G : EGraph L n) :
    G.rebuild.IsCongruent :=
  rebuildIter_isCongruent_of_le G.partition.numComponents G le_rfl

/-- Rebuilding coarsens `G.partition`. -/
theorem partitionLe_rebuild [∀ r, DecidableEq (L.Functions r)] (G : EGraph L n) :
    PartitionLe G.partition G.rebuild.partition :=
  partitionLe_rebuildIter G G.partition.numComponents

/-- Universal minimality property: `G.rebuild.partition` is the least congruent coarsening of
`G.partition`. -/
theorem rebuild_minimal [∀ r, DecidableEq (L.Functions r)]
    {G : EGraph L n} {q : Partition n}
    (hpq : PartitionLe G.partition q) (hcong : (EGraph.mk q G.nodes).IsCongruent) :
    PartitionLe G.rebuild.partition q :=
  rebuildIter_le_of_isCongruent hpq hcong G.partition.numComponents

/-- Rebuilding is monotone in both the starting partition and the e-node sets. -/
theorem rebuild_mono [∀ r, DecidableEq (L.Functions r)]
    {G₁ G₂ : EGraph L n}
    (hpart : PartitionLe G₁.partition G₂.partition)
    (hnodes : ∀ e, G₁.nodes e ⊆ G₂.nodes e) :
    PartitionLe G₁.rebuild.partition G₂.rebuild.partition := by
  refine rebuild_minimal (partitionLe_trans hpart (partitionLe_rebuild G₂)) ?_
  intro e₁ e₂ n₁ hn₁ n₂ hn₂ hcanon
  have h1 : n₁ ∈ G₂.rebuild.nodes e₁ := by simpa only [rebuild_nodes] using hnodes e₁ hn₁
  have h2 : n₂ ∈ G₂.rebuild.nodes e₂ := by simpa only [rebuild_nodes] using hnodes e₂ hn₂
  exact G₂.rebuild_isCongruent e₁ e₂ n₁ h1 n₂ h2 hcanon

/-- Rebuilding an already-congruent e-graph leaves it unchanged. -/
theorem rebuild_of_isCongruent [∀ r, DecidableEq (L.Functions r)]
    {G : EGraph L n} (hcong : G.IsCongruent) : G.rebuild = G :=
  rebuildIter_of_isCongruent hcong G.partition.numComponents

/-- Rebuilding is idempotent. -/
@[simp]
theorem rebuild_idempotent [∀ r, DecidableEq (L.Functions r)] (G : EGraph L n) :
    G.rebuild.rebuild = G.rebuild :=
  rebuild_of_isCongruent (rebuild_isCongruent G)

/-- Any `rebuildIter` step reaching `IsCongruent` equals `G.rebuild`. -/
theorem rebuildIter_eq_rebuild_of_isCongruent [∀ r, DecidableEq (L.Functions r)]
    {G : EGraph L n} {k : ℕ} (hk : (G.rebuildIter k).IsCongruent) :
    G.rebuildIter k = G.rebuild := by
  apply EGraph.ext
  · have hcong_r : (EGraph.mk G.rebuild.partition G.nodes).IsCongruent := by
      have heq : EGraph.mk G.rebuild.partition G.nodes = G.rebuild :=
        EGraph.ext rfl (rebuild_nodes G).symm
      rw [heq]
      exact rebuild_isCongruent G
    have hcong_k : (EGraph.mk (G.rebuildIter k).partition G.nodes).IsCongruent := by
      have heq : EGraph.mk (G.rebuildIter k).partition G.nodes = G.rebuildIter k :=
        EGraph.ext rfl (rebuildIter_nodes G k).symm
      rw [heq]
      exact hk
    exact partitionLe_antisymm
      (rebuildIter_le_of_isCongruent (partitionLe_rebuild G) hcong_r k)
      (rebuild_minimal (partitionLe_rebuildIter G k) hcong_k)
  · simp only [rebuildIter_nodes, rebuild_nodes]

/-- Decidability of `EGraph.IsCongruent`. -/
instance instDecidableIsCongruent [∀ r, DecidableEq (L.Functions r)] (G : EGraph L n) :
    Decidable G.IsCongruent :=
  decidable_of_iff (G.rebuildStep.partition = G.partition) (rebuildStep_partition_eq_self_iff G)

/-- Exact rebuilding depth (`main.tex:663-664`): the minimum number of `rebuildStep` passes
required for `G` to reach congruence closure. -/
def rebuildDepth [∀ r, DecidableEq (L.Functions r)] (G : EGraph L n) : ℕ :=
  Nat.find (p := fun k ↦ (G.rebuildIter k).IsCongruent)
    ⟨G.partition.numComponents, G.rebuild_isCongruent⟩

/-- `G.rebuildDepth ≤ k` iff `k` rebuild passes suffice for congruence closure. -/
theorem rebuildDepth_le_iff [∀ r, DecidableEq (L.Functions r)] (G : EGraph L n) (k : ℕ) :
    G.rebuildDepth ≤ k ↔ (G.rebuildIter k).IsCongruent := by
  constructor
  · intro hle
    have hmin : (G.rebuildIter G.rebuildDepth).IsCongruent :=
      Nat.find_spec (p := fun j ↦ (G.rebuildIter j).IsCongruent)
        ⟨G.partition.numComponents, G.rebuild_isCongruent⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    have hadd : G.rebuildIter (G.rebuildDepth + d) =
        (G.rebuildIter G.rebuildDepth).rebuildIter d := by
      simpa only [rebuildIter, Nat.add_comm] using
        Function.iterate_add_apply EGraph.rebuildStep d G.rebuildDepth G
    rw [hadd, rebuildIter_of_isCongruent hmin]
    exact hmin
  · intro hk
    exact Nat.find_min' (p := fun j ↦ (G.rebuildIter j).IsCongruent)
      ⟨G.partition.numComponents, G.rebuild_isCongruent⟩ hk

/-- `G.rebuildDepth` is always bounded by `G.partition.numComponents`. -/
theorem rebuildDepth_le_numComponents [∀ r, DecidableEq (L.Functions r)] (G : EGraph L n) :
    G.rebuildDepth ≤ G.partition.numComponents :=
  (rebuildDepth_le_iff G _).mpr (rebuild_isCongruent G)

/-- `G.rebuildDepth = 0` iff `G` is already congruent. -/
theorem rebuildDepth_eq_zero_iff [∀ r, DecidableEq (L.Functions r)] (G : EGraph L n) :
    G.rebuildDepth = 0 ↔ G.IsCongruent := by
  rw [← Nat.le_zero, rebuildDepth_le_iff, rebuildIter_zero]

/-- Monotonicity of rebuilding depth under intermediate coarsening (`main.tex:658-664`):
if `p₂` already incorporates valid congruence conclusions of `(p₁, E)` (i.e. `p₁ ≤ p₂ ≤ CC(p₁, E)`),
then rebuilding from `p₂` requires at most as many passes as rebuilding from `p₁`. -/
theorem rebuildDepth_le_of_partitionLe [∀ r, DecidableEq (L.Functions r)]
    {E : Fin n → Finset (ENode L (Fin n))} {p₁ p₂ : Partition n}
    (h₁₂ : PartitionLe p₁ p₂)
    (h₂cc : PartitionLe p₂ (EGraph.mk p₁ E).rebuild.partition) :
    (EGraph.mk p₂ E).rebuildDepth ≤ (EGraph.mk p₁ E).rebuildDepth := by
  rw [rebuildDepth_le_iff]
  set k := (EGraph.mk p₁ E).rebuildDepth
  have hk₁ : ((EGraph.mk p₁ E).rebuildIter k).IsCongruent :=
    (rebuildDepth_le_iff (EGraph.mk p₁ E) k).mp le_rfl
  have heq₁ : ((EGraph.mk p₁ E).rebuildIter k).partition = (EGraph.mk p₁ E).rebuild.partition :=
    congrArg EGraph.partition (rebuildIter_eq_rebuild_of_isCongruent hk₁)
  have hle₁ : PartitionLe (EGraph.mk p₁ E).rebuild.partition
      ((EGraph.mk p₂ E).rebuildIter k).partition := by
    rw [← heq₁]
    exact rebuildIter_mono (G₁ := EGraph.mk p₁ E) (G₂ := EGraph.mk p₂ E)
      h₁₂ (fun _ ↦ Finset.Subset.refl _) k
  have hcong_cc : (EGraph.mk (EGraph.mk p₁ E).rebuild.partition E).IsCongruent := by
    have heq : EGraph.mk (EGraph.mk p₁ E).rebuild.partition E = (EGraph.mk p₁ E).rebuild :=
      EGraph.ext rfl (rebuild_nodes (EGraph.mk p₁ E)).symm
    rw [heq]
    exact rebuild_isCongruent (EGraph.mk p₁ E)
  have hle₂ : PartitionLe ((EGraph.mk p₂ E).rebuildIter k).partition
      (EGraph.mk p₁ E).rebuild.partition :=
    rebuildIter_le_of_isCongruent (G := EGraph.mk p₂ E) h₂cc hcong_cc k
  have hpart : ((EGraph.mk p₂ E).rebuildIter k).partition = (EGraph.mk p₁ E).rebuild.partition :=
    partitionLe_antisymm hle₂ hle₁
  have hgraph : (EGraph.mk p₂ E).rebuildIter k = (EGraph.mk p₁ E).rebuild :=
    EGraph.ext hpart (by simp only [rebuildIter_nodes, rebuild_nodes])
  rw [hgraph]
  exact rebuild_isCongruent (EGraph.mk p₁ E)

/-! ### Insertion and Conservativity -/

/-- Add a single e-node `nd` (with children in `Fin n`) into a fresh singleton e-class `Fin.last n`
(`main.tex:284-290`). -/
def addFreshENode [∀ r, DecidableEq (L.Functions r)]
    (G : EGraph L n) (nd : ENode L (Fin n)) : EGraph L (n + 1) where
  partition := extendPartition G.partition
  nodes a :=
    a.lastCases {nd.map Fin.castSucc} fun e ↦ (G.nodes e).image (ENode.map Fin.castSucc)

@[simp]
theorem addFreshENode_partition [∀ r, DecidableEq (L.Functions r)]
    (G : EGraph L n) (nd : ENode L (Fin n)) :
    (G.addFreshENode nd).partition = extendPartition G.partition := by
  rfl

@[simp]
theorem addFreshENode_nodes_castSucc [∀ r, DecidableEq (L.Functions r)]
    (G : EGraph L n) (nd : ENode L (Fin n)) (e : Fin n) :
    (G.addFreshENode nd).nodes e.castSucc = (G.nodes e).image (ENode.map Fin.castSucc) := by
  simp [addFreshENode]

@[simp]
theorem addFreshENode_nodes_last [∀ r, DecidableEq (L.Functions r)]
    (G : EGraph L n) (nd : ENode L (Fin n)) :
    (G.addFreshENode nd).nodes (Fin.last n) = {nd.map Fin.castSucc} := by
  simp [addFreshENode]

/-- Conservativity of `addFreshENode` under rebuilding (`main.tex:284-290, 516-518`): if `G` is
already congruent, adding any fresh e-node `nd` in a fresh singleton class and rebuilding leaves
`G.partition` completely unchanged on all pre-existing e-classes `Fin n`. -/
theorem addFreshENode_rebuild_conservative [∀ r, DecidableEq (L.Functions r)]
    {G : EGraph L n} (hcong : G.IsCongruent) (nd : ENode L (Fin n)) (x y : Fin n) :
    (G.addFreshENode nd).rebuild.partition.rel x.castSucc y.castSucc = G.partition.rel x y := by
  by_cases hex : ∃ w : Fin n, ∃ nd' ∈ G.nodes w, nd'.canon G.partition = nd.canon G.partition
  · rcases hex with ⟨w, nd', hnd', hcanon'⟩
    let q := extendPartitionAttach G.partition w
    have hq_cast : ∀ a b : Fin n, q.rel a.castSucc b.castSucc = G.partition.rel a b :=
      fun a b ↦ rel_extendPartitionAttach_castSucc G.partition w a b
    have hq_cong : (EGraph.mk q (G.addFreshENode nd).nodes).IsCongruent := by
      intro e₁ e₂ m₁ hm₁ m₂ hm₂ hmeq
      induction e₁ using Fin.lastCases with
      | last =>
        simp only [addFreshENode_nodes_last, Finset.mem_singleton] at hm₁
        subst hm₁
        induction e₂ using Fin.lastCases with
        | last => exact q.refl _
        | cast y₂ =>
          simp only [addFreshENode_nodes_castSucc, Finset.mem_image] at hm₂
          rcases hm₂ with ⟨n₂, hn₂, rfl⟩
          have heq₂ : nd.canon G.partition = n₂.canon G.partition :=
            (ENode.canon_map_castSucc_eq_iff hq_cast).mp hmeq
          have hwy : G.partition.rel w y₂ = true :=
            hcong w y₂ nd' hnd' n₂ hn₂ (hcanon'.trans heq₂)
          simpa only [q, rel_extendPartitionAttach_last_castSucc] using hwy
      | cast x₁ =>
        simp only [addFreshENode_nodes_castSucc, Finset.mem_image] at hm₁
        rcases hm₁ with ⟨n₁, hn₁, rfl⟩
        induction e₂ using Fin.lastCases with
        | last =>
          simp only [addFreshENode_nodes_last, Finset.mem_singleton] at hm₂
          subst hm₂
          have heq₁ : n₁.canon G.partition = nd.canon G.partition :=
            (ENode.canon_map_castSucc_eq_iff hq_cast).mp hmeq
          have hxw : G.partition.rel x₁ w = true :=
            hcong x₁ w n₁ hn₁ nd' hnd' (heq₁.trans hcanon'.symm)
          simpa only [q, rel_extendPartitionAttach_castSucc_last] using hxw
        | cast y₂ =>
          simp only [addFreshENode_nodes_castSucc, Finset.mem_image] at hm₂
          rcases hm₂ with ⟨n₂, hn₂, rfl⟩
          have heq₁₂ : n₁.canon G.partition = n₂.canon G.partition :=
            (ENode.canon_map_castSucc_eq_iff hq_cast).mp hmeq
          simpa only [q, rel_extendPartitionAttach_castSucc] using
            hcong x₁ y₂ n₁ hn₁ n₂ hn₂ heq₁₂
    have hle : PartitionLe (G.addFreshENode nd).rebuild.partition q :=
      rebuild_minimal (extendPartition_le_attach G.partition w) hq_cong
    have hge : PartitionLe (extendPartition G.partition) (G.addFreshENode nd).rebuild.partition :=
      partitionLe_rebuild (G.addFreshENode nd)
    exact Bool.eq_iff_iff.mpr ⟨fun h ↦ by simpa [q] using hle.rel h,
      fun h ↦ hge.rel (by simpa using h)⟩
  · have hq_cast : ∀ a b : Fin n,
        (extendPartition G.partition).rel a.castSucc b.castSucc = G.partition.rel a b :=
      fun a b ↦ rel_extendPartition_castSucc G.partition a b
    have hcong' : (G.addFreshENode nd).IsCongruent := by
      intro e₁ e₂ m₁ hm₁ m₂ hm₂ hmeq
      induction e₁ using Fin.lastCases with
      | last =>
        simp only [addFreshENode_nodes_last, Finset.mem_singleton] at hm₁
        subst hm₁
        induction e₂ using Fin.lastCases with
        | last => exact (extendPartition G.partition).refl _
        | cast y₂ =>
          simp only [addFreshENode_nodes_castSucc, Finset.mem_image] at hm₂
          rcases hm₂ with ⟨n₂, hn₂, rfl⟩
          have heq₂ : nd.canon G.partition = n₂.canon G.partition :=
            (ENode.canon_map_castSucc_eq_iff hq_cast).mp hmeq
          exact absurd ⟨y₂, n₂, hn₂, heq₂.symm⟩ hex
      | cast x₁ =>
        simp only [addFreshENode_nodes_castSucc, Finset.mem_image] at hm₁
        rcases hm₁ with ⟨n₁, hn₁, rfl⟩
        induction e₂ using Fin.lastCases with
        | last =>
          simp only [addFreshENode_nodes_last, Finset.mem_singleton] at hm₂
          subst hm₂
          have heq₁ : n₁.canon G.partition = nd.canon G.partition :=
            (ENode.canon_map_castSucc_eq_iff hq_cast).mp hmeq
          exact absurd ⟨x₁, n₁, hn₁, heq₁⟩ hex
        | cast y₂ =>
          simp only [addFreshENode_nodes_castSucc, Finset.mem_image] at hm₂
          rcases hm₂ with ⟨n₂, hn₂, rfl⟩
          have heq₁₂ : n₁.canon G.partition = n₂.canon G.partition :=
            (ENode.canon_map_castSucc_eq_iff hq_cast).mp hmeq
          simpa using hcong x₁ y₂ n₁ hn₁ n₂ hn₂ heq₁₂
    rw [rebuild_of_isCongruent hcong']
    exact rel_extendPartition_castSucc G.partition x y

/-- `addFreshENode` preserves representation of all pre-existing terms under `Fin.castSucc`. -/
theorem addFreshENode_represents_castSucc [∀ r, DecidableEq (L.Functions r)]
    (G : EGraph L n) (nd : ENode L (Fin n)) {c : Fin n} {t : L.Term Empty}
    (hrep : G.Represents c t) :
    (G.addFreshENode nd).Represents c.castSucc t := by
  induction hrep with
  | @func c₀ c' _ f cs ts hrel hmem _ ih =>
    refine Represents.func (c' := c'.castSucc) f (Fin.castSucc ∘ cs) ts (by simpa using hrel) ?_ ih
    simp only [addFreshENode_nodes_castSucc]
    exact Finset.mem_image.mpr ⟨ENode.mk _ f cs, hmem, rfl⟩

/-- Result of inserting an e-node or term into an e-graph (`main.tex:284-290`), recording the
extended size, graph, embedding of prior e-class IDs, and the root e-class ID. -/
structure InsertionResult (L : Language.{u, v}) (n : ℕ) where
  /-- Number of e-classes after insertion. -/
  size : ℕ
  /-- E-graph after insertion. -/
  graph : EGraph L size
  /-- Embedding of pre-existing e-class IDs into the extended e-graph. -/
  embed : Fin n → Fin size
  /-- E-class ID representing the inserted e-node or term. -/
  root : Fin size

/-- Hash-consed e-node insertion (`main.tex:284-290`): reuses an existing e-class if
`hashconsLookup` finds a congruent e-node, otherwise allocates a fresh singleton e-class. -/
def insertENode [∀ r, DecidableEq (L.Functions r)]
    (G : EGraph L n) (nd : ENode L (Fin n)) : InsertionResult L n :=
  match G.hashconsLookup nd with
  | some r => ⟨n, G, id, r⟩
  | none => ⟨n + 1, G.addFreshENode nd, Fin.castSucc, Fin.last n⟩

/-- Soundness and conservativity of `insertENode`: preserves congruence, preserves prior
equivalences conservatively, preserves all represented terms, and represents `nd` at `root`. -/
theorem insertENode_spec [∀ r, DecidableEq (L.Functions r)]
    {G : EGraph L n} (hcong : G.IsCongruent) (nd : ENode L (Fin n)) :
    let res := G.insertENode nd
    res.graph.IsCongruent ∧
    (∀ x y : Fin n,
      res.graph.partition.rel (res.embed x) (res.embed y) = G.partition.rel x y) ∧
    (∀ c : Fin n, ∀ t : L.Term Empty,
      G.Represents c t → res.graph.Represents (res.embed c) t) ∧
    (∀ ts : Fin nd.arity → L.Term Empty,
      (∀ i, res.graph.Represents (res.embed (nd.children i)) (ts i)) →
      res.graph.Represents res.root (.func nd.func ts)) := by
  dsimp only [insertENode]
  cases h : G.hashconsLookup nd with
  | some r =>
    obtain ⟨e, ⟨nd', hmem', hcanon'⟩, rfl⟩ := hashconsLookup_eq_some_iff G nd r h
    refine ⟨hcong, fun _ _ ↦ rfl, fun _ _ ht ↦ ht, fun ts hts ↦ ?_⟩
    rcases nd with ⟨r₀, f₀, cs₀⟩
    rcases nd' with ⟨r₁, f₁, cs₁⟩
    obtain ⟨hr, hf, hc⟩ := ENode.canon_eq_iff.mp hcanon'
    dsimp only at hr hf hc
    subst hr
    have hf' : f₁ = f₀ := eq_of_heq hf
    subst f₁
    refine Represents.func f₀ cs₁ ts (partitionRep_rel G.partition e) hmem' fun i ↦ ?_
    exact represents_of_rel (hc i) (hts i)
  | none =>
    have hno : ∀ e : Fin n, ∀ nd' ∈ G.nodes e,
        nd'.canon G.partition ≠ nd.canon G.partition := by
      simp only [hashconsLookup, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq,
        not_exists, not_and] at h
      intro e nd' hmem'
      exact h e (List.mem_finRange e) nd' hmem'
    have hcong' : (G.addFreshENode nd).IsCongruent := by
      intro e₁ e₂ m₁ hm₁ m₂ hm₂ hmeq
      have hq_cast : ∀ a b : Fin n,
          (extendPartition G.partition).rel a.castSucc b.castSucc = G.partition.rel a b :=
        fun a b ↦ rel_extendPartition_castSucc G.partition a b
      induction e₁ using Fin.lastCases with
      | last =>
        simp only [addFreshENode_nodes_last, Finset.mem_singleton] at hm₁
        subst hm₁
        induction e₂ using Fin.lastCases with
        | last => exact (extendPartition G.partition).refl _
        | cast y₂ =>
          simp only [addFreshENode_nodes_castSucc, Finset.mem_image] at hm₂
          rcases hm₂ with ⟨n₂, hn₂, rfl⟩
          exact absurd ((ENode.canon_map_castSucc_eq_iff hq_cast).mp hmeq).symm (hno y₂ n₂ hn₂)
      | cast x₁ =>
        simp only [addFreshENode_nodes_castSucc, Finset.mem_image] at hm₁
        rcases hm₁ with ⟨n₁, hn₁, rfl⟩
        induction e₂ using Fin.lastCases with
        | last =>
          simp only [addFreshENode_nodes_last, Finset.mem_singleton] at hm₂
          subst hm₂
          exact absurd ((ENode.canon_map_castSucc_eq_iff hq_cast).mp hmeq) (hno x₁ n₁ hn₁)
        | cast y₂ =>
          simp only [addFreshENode_nodes_castSucc, Finset.mem_image] at hm₂
          rcases hm₂ with ⟨n₂, hn₂, rfl⟩
          have heq₁₂ := (ENode.canon_map_castSucc_eq_iff hq_cast).mp hmeq
          simpa using hcong x₁ y₂ n₁ hn₁ n₂ hn₂ heq₁₂
    refine ⟨hcong', fun x y ↦ rel_extendPartition_castSucc G.partition x y,
      fun c t ht ↦ addFreshENode_represents_castSucc G nd ht, fun ts hts ↦ ?_⟩
    rcases nd with ⟨r₀, f₀, cs₀⟩
    refine Represents.func f₀ (fun i ↦ (cs₀ i).castSucc) ts
      (rel_extendPartition_last_last G.partition) ?_ hts
    simp [addFreshENode_nodes_last, ENode.map]

private def foldInsertTuple {r n : ℕ}
    (step : ∀ (_i : Fin r) {m : ℕ}, EGraph L m → InsertionResult L m)
    (G : EGraph L n) :
    ∀ (k : ℕ) (_hk : k ≤ r),
      Σ m, EGraph L m × (Fin n → Fin m) × (Fin k → Fin m)
  | 0, _ => ⟨n, G, id, Fin.elim0⟩
  | k + 1, hk =>
    let prev := foldInsertTuple step G k (Nat.le_of_succ_le hk)
    let ext := step ⟨k, hk⟩ prev.2.1
    ⟨ext.size, ext.graph, ext.embed ∘ prev.2.2.1,
      Fin.snoc (ext.embed ∘ prev.2.2.2) ext.root⟩

/-- Bottom-up hash-consed term insertion (`main.tex:284-290`). -/
def insertTerm [∀ r, DecidableEq (L.Functions r)] :
    ∀ {n : ℕ}, EGraph L n → L.Term Empty → InsertionResult L n
  | _, _, .var e => Empty.elim e
  | _, G, .func f ts =>
    let acc := foldInsertTuple (fun i _ G' ↦ insertTerm G' (ts i)) G _ le_rfl
    let res := acc.2.1.insertENode (ENode.mk _ f acc.2.2.2)
    ⟨res.size, res.graph, res.embed ∘ acc.2.2.1, res.root⟩

private theorem foldInsertTuple_spec {r n : ℕ}
    {step : ∀ (_i : Fin r) {m : ℕ}, EGraph L m → InsertionResult L m}
    {ts : Fin r → L.Term Empty}
    (hstep : ∀ (i : Fin r) {m : ℕ} (H : EGraph L m), H.IsCongruent →
      let res := step i H
      res.graph.IsCongruent ∧
      (∀ x y : Fin m,
        res.graph.partition.rel (res.embed x) (res.embed y) = H.partition.rel x y) ∧
      (∀ c : Fin m, ∀ t : L.Term Empty,
        H.Represents c t → res.graph.Represents (res.embed c) t) ∧
      res.graph.Represents res.root (ts i))
    {G : EGraph L n} (hcong : G.IsCongruent) :
    ∀ (k : ℕ) (hk : k ≤ r),
      let acc := foldInsertTuple step G k hk
      acc.2.1.IsCongruent ∧
      (∀ x y : Fin n,
        acc.2.1.partition.rel (acc.2.2.1 x) (acc.2.2.1 y) = G.partition.rel x y) ∧
      (∀ c : Fin n, ∀ t : L.Term Empty,
        G.Represents c t → acc.2.1.Represents (acc.2.2.1 c) t) ∧
      (∀ i : Fin k, acc.2.1.Represents (acc.2.2.2 i) (ts ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩))
  | 0, _ => ⟨hcong, fun _ _ ↦ rfl, fun _ _ h ↦ h, fun i ↦ Fin.elim0 i⟩
  | k + 1, hk => by
    have ih := foldInsertTuple_spec hstep hcong k (Nat.le_of_succ_le hk)
    rcases ih with ⟨hcong_p, hcons_p, hrep_p, hargs_p⟩
    set prev := foldInsertTuple step G k (Nat.le_of_succ_le hk)
    have hs := hstep ⟨k, hk⟩ prev.2.1 hcong_p
    rcases hs with ⟨hcong_e, hcons_e, hrep_e, hroot_e⟩
    refine ⟨hcong_e, ?_, ?_, ?_⟩
    · intro x y
      simp only [foldInsertTuple, Function.comp_apply]
      rw [hcons_e, hcons_p]
    · intro c t hc
      simp only [foldInsertTuple, Function.comp_apply]
      exact hrep_e _ _ (hrep_p c t hc)
    · intro i
      simp only [foldInsertTuple]
      induction i using Fin.lastCases with
      | last =>
        simpa only [Fin.snoc_last, Fin.val_last] using hroot_e
      | cast j =>
        simpa only [Fin.snoc_castSucc, Function.comp_apply, Fin.val_castSucc] using
          hrep_e _ _ (hargs_p j)

/-- Bottom-up term insertion preserves congruence, extends `G.partition` conservatively on all
pre-existing e-classes, preserves all prior representations, and represents `t` at `res.root`
(`main.tex:284-290`). -/
theorem insertTerm_sound [∀ r, DecidableEq (L.Functions r)]
    {G : EGraph L n} (hcong : G.IsCongruent) (t : L.Term Empty) :
    let res := G.insertTerm t
    res.graph.IsCongruent ∧
    (∀ x y : Fin n,
      res.graph.partition.rel (res.embed x) (res.embed y) = G.partition.rel x y) ∧
    (∀ c : Fin n, ∀ s : L.Term Empty,
      G.Represents c s → res.graph.Represents (res.embed c) s) ∧
    res.graph.Represents res.root t := by
  induction t generalizing n with
  | var e => exact Empty.elim e
  | func f ts ih =>
    have hfold := foldInsertTuple_spec (step := fun i _ G' ↦ G'.insertTerm (ts i))
      (ts := ts) (fun i _ H hH ↦ ih i hH) hcong _ le_rfl
    rcases hfold with ⟨hcong_a, hcons_a, hrep_a, hargs_a⟩
    set acc := foldInsertTuple (fun i _ G' ↦ G'.insertTerm (ts i)) G _ le_rfl
    have hen := insertENode_spec hcong_a (ENode.mk _ f acc.2.2.2)
    rcases hen with ⟨hcong_r, hcons_r, hrep_r, hroot_r⟩
    refine ⟨hcong_r, ?_, ?_, ?_⟩
    · intro x y
      simp only [insertTerm, Function.comp_apply]
      rw [hcons_r, hcons_a]
    · intro c s hs
      simp only [insertTerm, Function.comp_apply]
      exact hrep_r _ _ (hrep_a c s hs)
    · simp only [insertTerm]
      exact hroot_r ts fun i ↦ hrep_r _ _ (hargs_a i)

/-! ### Top-Down E-Matching -/

/-- Top-down e-matching (`main.tex:304-311`): substitution `σ : V → Fin n` matches pattern
`p : L.Term V` at e-class `c` in `G`. -/
inductive Matches {V : Type w} (G : EGraph L n) : Fin n → L.Term V → (V → Fin n) → Prop
  | var {c : Fin n} {v : V} {σ : V → Fin n}
      (hrel : G.partition.rel c (σ v) = true) :
      Matches G c (.var v) σ
  | func {c c' : Fin n} {r : ℕ} {f : L.Functions r} {cs : Fin r → Fin n}
      {ps : Fin r → L.Term V} {σ : V → Fin n}
      (hrel : G.partition.rel c c' = true)
      (hmem : (ENode.mk r f cs) ∈ G.nodes c')
      (hargs : ∀ i, Matches G (cs i) (ps i) σ) :
      Matches G c (.func f ps) σ

/-- E-matching is invariant under equivalent root e-classes. -/
theorem matches_of_rel {V : Type w} {G : EGraph L n} {c₁ c₂ : Fin n}
    {p : L.Term V} {σ : V → Fin n}
    (hrel : G.partition.rel c₁ c₂ = true) (hm : G.Matches c₂ p σ) :
    G.Matches c₁ p σ := by
  cases hm with
  | var hrel' => exact Matches.var (G.partition.trans hrel hrel')
  | func hrel' hmem hargs => exact Matches.func (G.partition.trans hrel hrel') hmem hargs

/-- E-matching is invariant under pointwise `G.partition`-equivalent substitutions. -/
theorem matches_of_subst_rel {V : Type w} {G : EGraph L n} {c : Fin n}
    {p : L.Term V} {σ τ : V → Fin n}
    (hστ : ∀ v, G.partition.rel (σ v) (τ v) = true) (hm : G.Matches c p σ) :
    G.Matches c p τ := by
  induction hm with
  | var hrel => exact Matches.var (G.partition.trans hrel (hστ _))
  | func hrel hmem _ ih => exact Matches.func hrel hmem fun i ↦ ih i hστ

/-- E-matching is monotone under coarsening of `partition` and inclusion of `nodes`. -/
theorem matches_mono {V : Type w} {G₁ G₂ : EGraph L n}
    (hpart : PartitionLe G₁.partition G₂.partition)
    (hnodes : ∀ e, G₁.nodes e ⊆ G₂.nodes e)
    {c : Fin n} {p : L.Term V} {σ : V → Fin n} (hm : G₁.Matches c p σ) :
    G₂.Matches c p σ := by
  induction hm with
  | var hrel => exact Matches.var (hpart.rel hrel)
  | func hrel hmem _ ih => exact Matches.func (hpart.rel hrel) (hnodes _ hmem) ih

/-- Soundness of e-matching (`main.tex:304-311`): if `σ` matches `p` at `c` and every `σ v`
represents `θ v`, then `c` represents the instantiated term `p.subst θ`. -/
theorem matches_sound {V : Type w} {G : EGraph L n} {c : Fin n}
    {p : L.Term V} {σ : V → Fin n} {θ : V → L.Term Empty}
    (hm : G.Matches c p σ) (hθ : ∀ v, G.Represents (σ v) (θ v)) :
    G.Represents c (p.subst θ) := by
  induction hm with
  | var hrel => exact represents_of_rel hrel (hθ _)
  | func hrel hmem _ ih => exact Represents.func _ _ _ hrel hmem fun i ↦ ih i hθ

private theorem exists_represents_of_mem_varFinset {V : Type w} [DecidableEq V]
    {G : EGraph L n} {c : Fin n} {p : L.Term V} {θ : V → L.Term Empty}
    (hrep : G.Represents c (p.subst θ)) :
    ∀ v ∈ p.varFinset, ∃ e : Fin n, G.Represents e (θ v) := by
  induction p generalizing c with
  | var w =>
    intro v hv
    simp only [Term.varFinset, Finset.mem_singleton] at hv
    subst hv
    exact ⟨c, hrep⟩
  | func f ps ih =>
    intro v hv
    simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨i, hvi⟩
    cases hrep with
    | func _ cs _ _ _ hargs => exact ih i (hargs i) v hvi

/-- Completeness of e-matching (`main.tex:304-311`): in a congruence-closed e-graph, whenever
e-class `c` represents `p.subst θ`, there exists a match substitution `σ` witnessing
`G.Matches c p σ` and representing `θ v` at `σ v` for every metavariable `v` occurring in `p`. -/
theorem matches_complete {V : Type w} [DecidableEq V] {G : EGraph L n} (hcong : G.IsCongruent)
    {c : Fin n} {p : L.Term V} {θ : V → L.Term Empty}
    (hrep : G.Represents c (p.subst θ)) :
    ∃ σ : V → Fin n, G.Matches c p σ ∧ ∀ v ∈ p.varFinset, G.Represents (σ v) (θ v) := by
  classical
  let σ : V → Fin n := fun v ↦
    if h : ∃ e : Fin n, G.Represents e (θ v) then Classical.choose h else c
  have hσ_rep : ∀ v, (∃ e, G.Represents e (θ v)) → G.Represents (σ v) (θ v) := by
    intro v hv
    simp only [σ, hv, ↓reduceDIte]
    exact Classical.choose_spec hv
  have hmatch : ∀ {e : Fin n} (q : L.Term V), G.Represents e (q.subst θ) → G.Matches e q σ := by
    intro e q hq
    induction q generalizing e with
    | var v =>
      have hv : G.Represents (σ v) (θ v) := hσ_rep v ⟨e, hq⟩
      exact Matches.var (represents_unique_of_isCongruent hcong hq hv)
    | func f qs ih =>
      cases hq with
      | func _ cs _ hrel hmem hargs =>
        exact Matches.func hrel hmem fun i ↦ ih i (hargs i)
  refine ⟨σ, hmatch p hrep, fun v hv ↦ hσ_rep v (exists_represents_of_mem_varFinset hrep v hv)⟩

end EGraph

/-! ### Concrete `Batteries.UnionFind` Realization via `CslibFrontier` -/

/-- A concrete e-graph realizing its e-class equivalence via
`Cslib.DataStructure.DisjointSet.UnionFind` (`main.tex:249, 259-260`). -/
structure UnionFindEGraph (L : Language.{u, v}) (n : ℕ) where
  /-- Concrete disjoint-set forest with union by rank and path compression. -/
  uf : UnionFind.State n
  /-- E-class map storing e-nodes per e-class identifier. -/
  nodes : Fin n → Finset (ENode L (Fin n))

/-- Representation relation coupling an abstract `EGraph L n` with a concrete `UnionFindEGraph L n`.
-/
def UnionFindEGraph.Realizes {L : Language.{u, v}} {n : ℕ}
    (G : EGraph L n) (U : UnionFindEGraph L n) : Prop :=
  UnionFind.Rep G.partition U.uf ∧ G.nodes = U.nodes

/-- Execute a concrete union operation on `UnionFindEGraph`, returning the updated e-graph,
effective-merge flag, and parent-pointer step count. -/
def UnionFindEGraph.union {L : Language.{u, v}} {n : ℕ}
    (U : UnionFindEGraph L n) (x y : Fin n) : UnionFindEGraph L n × Bool × ℕ :=
  let res := UnionFind.step U.uf (.union x y)
  (⟨res.state, U.nodes⟩, res.answer, res.trace)

/-- Execute a concrete equivalence query on `UnionFindEGraph`, returning the updated e-graph,
Boolean answer, and parent-pointer step count. -/
def UnionFindEGraph.same {L : Language.{u, v}} {n : ℕ}
    (U : UnionFindEGraph L n) (x y : Fin n) : UnionFindEGraph L n × Bool × ℕ :=
  let res := UnionFind.step U.uf (.same x y)
  (⟨res.state, U.nodes⟩, res.answer, res.trace)

/-- Initial concrete union-find e-graph for the discrete partition on `Fin n`. -/
theorem unionFindEGraph_init {L : Language.{u, v}} (n : ℕ)
    (nodes : Fin n → Finset (ENode L (Fin n))) :
    UnionFindEGraph.Realizes ⟨Partition.discrete n, nodes⟩ ⟨UnionFind.init n, nodes⟩ :=
  ⟨UnionFind.rep_init n, rfl⟩

/-- Correctness and `O(log n)` step bound of concrete `UnionFindEGraph.union`, inherited directly
from `CslibFrontier.DataStructure.DisjointSet.UnionFind`. -/
theorem unionFindEGraph_union_correct {L : Language.{u, v}} {n : ℕ}
    {G : EGraph L n} {U : UnionFindEGraph L n}
    (hrep : U.Realizes G) (x y : Fin n) :
    let res := U.union x y
    res.1.Realizes (G.union x y) ∧
    res.2.1 = !G.partition.rel x y ∧
    res.2.2 ≤ 2 * (Nat.log 2 n + 1) + 1 := by
  have hr : (UnionFind.impl n).rep G.partition U.uf := by
    rw [UnionFind.impl_rep]
    exact hrep.1
  have hcorr := (UnionFind.impl n).correct (o := .union x y) hr trivial rfl
  have hbd := UnionFind.stepBound n (o := .union x y) hr trivial rfl
  rcases hcorr with ⟨s', hstep, hrep'⟩
  rw [UnionFind.impl_rep] at hrep'
  have ⟨hs', hans⟩ := Prod.mk.inj hstep
  subst hs'
  exact ⟨⟨hrep', hrep.2⟩, hans, hbd⟩

/-- Correctness and `O(log n)` step bound of concrete `UnionFindEGraph.same`. -/
theorem unionFindEGraph_same_correct {L : Language.{u, v}} {n : ℕ}
    {G : EGraph L n} {U : UnionFindEGraph L n}
    (hrep : U.Realizes G) (x y : Fin n) :
    let res := U.same x y
    res.1.Realizes G ∧
    res.2.1 = G.partition.rel x y ∧
    res.2.2 ≤ 2 * (Nat.log 2 n + 1) := by
  have hr : (UnionFind.impl n).rep G.partition U.uf := by
    rw [UnionFind.impl_rep]
    exact hrep.1
  have hcorr := (UnionFind.impl n).correct (o := .same x y) hr trivial rfl
  have hbd := UnionFind.stepBound n (o := .same x y) hr trivial rfl
  rcases hcorr with ⟨s', hstep, hrep'⟩
  rw [UnionFind.impl_rep] at hrep'
  have ⟨hs', hans⟩ := Prod.mk.inj hstep
  subst hs'
  exact ⟨⟨hrep', hrep.2⟩, hans, hbd⟩

end EGraphAPI

end Papers.arxiv_2305_19203
