module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dong Chen, Jian Liu, Jie Wu, Guo-Wei Wei,
   "Persistent hyperdigraph homology and persistent hyperdigraph Laplacians", arXiv:2304.00345,
   https://arxiv.org/abs/2304.00345v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Hypergraph.Defs
public import Mathlib.Data.List.Chain
public import Papers.arxiv_2304_00345.Hyperdigraph

import TauCeti.Algebra.BigOperators.AlternatingSum

/-!
# Path Complexes, Acyclic Digraphs, and GLMY Path Homology Comparison

This module formalizes path complexes, path complexes of directed graphs, embedding of acyclic
digraph path complexes into hypergraphs and hyperdigraphs, the GLMY path chain complex, and the
canonical isomorphism between embedded hyperdigraph homology and GLMY path homology for nodup path
complexes under standard Lean axioms.

## Main declarations

- `PathComplex`, `Digraph.toPathComplex`, `Digraph.IsAcyclic.nodup_mem_toPathComplex`,
  `Digraph.IsAcyclic.toFinset_injOn_toPathComplex`, `Digraph.IsAcyclic.toHypergraph`,
  `Digraph.IsAcyclic.toPathComplexEquivHypergraphEdges`: path complexes and DAG hypergraph
  embeddings.
- `PathComplex.toHyperdigraph`, `Digraph.IsAcyclic.toHyperdigraph`: embedding nodup path complexes
  and DAGs into hyperdigraphs.
- `PathChain`, `pathBoundary`, `pathChainSubmodule`, `pathInfSubmodule`, `PathHomology`,
  `seqToPathChain`, `hyperdigraphPathInfEquiv`, `hyperdigraphPathHomologyEquiv`: GLMY path
  homology and isomorphism with embedded hyperdigraph homology.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2304_00345

open Finsupp

/-! ### 1. Path complexes and acyclic digraphs -/

section PathComplexes

/-- A path complex on a vertex type `V` is a collection of nonempty finite sequences closed under
dropping the first vertex (`tail`) and the last vertex (`dropLast`) on paths of length at least
`2`. -/
@[ext]
structure PathComplex (V : Type*) where
  /-- The set of elementary paths (sequences) belonging to the path complex. -/
  paths : Set (List V)
  /-- Every path in the complex is nonempty. -/
  nonempty' : ∀ l ∈ paths, l ≠ []
  /-- Dropping the initial vertex of a path of length at least `2` yields a path in the complex.
  -/
  tail_mem' : ∀ l ∈ paths, 2 ≤ l.length → l.tail ∈ paths
  /-- Dropping the final vertex of a path of length at least `2` yields a path in the complex. -/
  dropLast_mem' : ∀ l ∈ paths, 2 ≤ l.length → l.dropLast ∈ paths

/-- The path complex of a directed graph `D`, consisting of all nonempty directed walks
(nonempty `List.IsChain D.Adj` sequences). -/
def Digraph.toPathComplex {V : Type*} (D : _root_.Digraph V) : PathComplex V where
  paths := {l : List V | l ≠ [] ∧ l.IsChain D.Adj}
  nonempty' _ hl := hl.1
  tail_mem' l hl hlen := by
    cases l with
    | nil => exact False.elim (hl.1 rfl)
    | cons _ t =>
      cases t with
      | nil => simp at hlen
      | cons b u => exact ⟨List.cons_ne_nil b u, hl.2.tail⟩
  dropLast_mem' l hl hlen := by
    refine ⟨List.ne_nil_of_length_pos (by simp [List.length_dropLast]; omega), ?_⟩
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.length_dropLast] at hi
    rw [List.getElem_dropLast (by omega), List.getElem_dropLast (by omega)]
    exact (List.isChain_iff_getElem.mp hl.2) i (by omega)

/-- Membership characterization for `(Digraph.toPathComplex D).paths`. -/
@[simp]
theorem Digraph.mem_toPathComplex_paths_iff {V : Type*} (D : _root_.Digraph V) (l : List V) :
    l ∈ (Digraph.toPathComplex D).paths ↔ l ≠ [] ∧ l.IsChain D.Adj :=
  Iff.rfl

private theorem transGen_getElem_of_isChain {V : Type*} {D : _root_.Digraph V} {l : List V}
    (hc : l.IsChain D.Adj) :
    ∀ {d i : ℕ} (hi : i + (d + 1) < l.length),
      Relation.TransGen D.Adj l[i] l[i + (d + 1)]
  | 0, i, hi => .single ((List.isChain_iff_getElem.mp hc) i hi)
  | d + 1, i, hi =>
    .tail (transGen_getElem_of_isChain hc (d := d) (by omega))
      ((List.isChain_iff_getElem.mp hc) (i + d + 1) (by omega))

/-- Every directed path in the path complex of an acyclic digraph has pairwise distinct vertices.
-/
theorem Digraph.IsAcyclic.nodup_mem_toPathComplex {V : Type*} {D : _root_.Digraph V}
    (hD : D.IsAcyclic) {l : List V} (hl : l ∈ (Digraph.toPathComplex D).paths) :
    l.Nodup := by
  rw [List.nodup_iff_injective_get]
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
    have htr := transGen_getElem_of_isChain hl.2 (i := i.val) (d := d) (by omega)
    have heq : l[i.val + (d + 1)] = l[i.val] := by
      have : i.val + (d + 1) = j.val := by omega
      simp_rw [this]
      exact hij.symm
    exact hD l[i.val] (heq ▸ htr)
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hgt
    have htr := transGen_getElem_of_isChain hl.2 (i := j.val) (d := d) (by omega)
    have heq : l[j.val + (d + 1)] = l[j.val] := by
      have : j.val + (d + 1) = i.val := by omega
      simp_rw [this]
      exact hij
    exact hD l[j.val] (heq ▸ htr)

private theorem eq_of_isChain_toFinset_eq {V : Type*} [DecidableEq V] {D : _root_.Digraph V}
    (hD : D.IsAcyclic) :
    ∀ {l₁ l₂ : List V}, l₁ ≠ [] → l₁.IsChain D.Adj → l₂ ≠ [] → l₂.IsChain D.Adj →
      l₁.toFinset = l₂.toFinset → l₁ = l₂
  | [], _, h₁, _, _, _, _ => False.elim (h₁ rfl)
  | _, [], _, _, h₂, _, _ => False.elim (h₂ rfl)
  | a₁ :: t₁, a₂ :: t₂, _, hc₁, _, hc₂, hset => by
    have ha : a₁ = a₂ := by
      by_contra hne
      have ha₁_mem : a₁ ∈ (a₂ :: t₂).toFinset := hset ▸ List.mem_toFinset.mpr (by simp)
      have ha₂_mem : a₂ ∈ (a₁ :: t₁).toFinset := hset.symm ▸ List.mem_toFinset.mpr (by simp)
      obtain ⟨k, hk, hlk⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp ha₁_mem)
      obtain ⟨m, hm, hlm⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp ha₂_mem)
      cases k with
      | zero => exact hne (by simpa using hlk.symm)
      | succ d₂ =>
        cases m with
        | zero => exact hne (by simpa using hlm)
        | succ d₁ =>
          have h₂₁ : Relation.TransGen D.Adj a₂ a₁ := by
            have ht := transGen_getElem_of_isChain hc₂ (i := 0) (d := d₂) (by simpa using hk)
            simpa [hlk] using ht
          have h₁₂ : Relation.TransGen D.Adj a₁ a₂ := by
            have ht := transGen_getElem_of_isChain hc₁ (i := 0) (d := d₁) (by simpa using hm)
            simpa [hlm] using ht
          exact hD a₁ (h₁₂.trans h₂₁)
    subst ha
    congr 1
    have hn₁ := Digraph.IsAcyclic.nodup_mem_toPathComplex hD ⟨List.cons_ne_nil a₁ t₁, hc₁⟩
    have hn₂ := Digraph.IsAcyclic.nodup_mem_toPathComplex hD ⟨List.cons_ne_nil a₁ t₂, hc₂⟩
    have htset : t₁.toFinset = t₂.toFinset := by
      have herase := congrArg (fun s : Finset V ↦ s.erase a₁) hset
      simpa [List.toFinset_cons, Finset.erase_insert, List.mem_toFinset,
        (List.nodup_cons.mp hn₁).1, (List.nodup_cons.mp hn₂).1] using herase
    cases t₁ with
    | nil =>
      cases t₂ with
      | nil => rfl
      | cons b₂ _ =>
        have hb₂ : b₂ ∈ ([] : List V).toFinset := htset ▸ List.mem_toFinset.mpr (by simp)
        simp at hb₂
    | cons b₁ u₁ =>
      cases t₂ with
      | nil =>
        have hb₁ : b₁ ∈ ([] : List V).toFinset := htset.symm ▸ List.mem_toFinset.mpr (by simp)
        simp at hb₁
      | cons b₂ u₂ =>
        exact eq_of_isChain_toFinset_eq hD (List.cons_ne_nil b₁ u₁) hc₁.tail
          (List.cons_ne_nil b₂ u₂) hc₂.tail htset

/-- On an acyclic digraph, mapping each directed path to its underlying vertex set is injective,
so its path complex embeds into a hypergraph. -/
theorem Digraph.IsAcyclic.toFinset_injOn_toPathComplex {V : Type*} [DecidableEq V]
    {D : _root_.Digraph V} (hD : D.IsAcyclic) :
    Set.InjOn List.toFinset (Digraph.toPathComplex D).paths :=
  fun _ hl₁ _ hl₂ hset ↦ eq_of_isChain_toFinset_eq hD hl₁.1 hl₁.2 hl₂.1 hl₂.2 hset

/-- The hypergraph associated to a digraph `D`, with vertex set `Set.univ` and hyperedges
given by the underlying vertex sets of nonempty directed paths in `D`. -/
def pathComplexToHypergraph {V : Type*} (D : _root_.Digraph V) :
    _root_.Hypergraph V where
  vertexSet := Set.univ
  edgeSet := {s : Set V | ∃ l ∈ (Digraph.toPathComplex D).paths, {v : V | v ∈ l} = s}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Canonical bijection between directed paths of an acyclic digraph `D` and the hyperedges of
`pathComplexToHypergraph D`. -/
def Digraph.IsAcyclic.toPathComplexEquivHypergraphEdges {V : Type*} {D : _root_.Digraph V}
    (hD : D.IsAcyclic) :
    (Digraph.toPathComplex D).paths ≃ (pathComplexToHypergraph D).edgeSet := by
  classical
  let f : (Digraph.toPathComplex D).paths → (pathComplexToHypergraph D).edgeSet :=
    fun l ↦ ⟨{v : V | v ∈ l.1}, ⟨l.1, l.2, rfl⟩⟩
  exact Equiv.ofBijective f
    ⟨fun ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ heq ↦ Subtype.ext <| by
        have hset : l₁.toFinset = l₂.toFinset := by
          ext v
          have hv : v ∈ (f ⟨l₁, hl₁⟩ : Set V) ↔ v ∈ (f ⟨l₂, hl₂⟩ : Set V) := by rw [heq]
          simpa [f, List.mem_toFinset] using hv
        exact Digraph.IsAcyclic.toFinset_injOn_toPathComplex hD hl₁ hl₂ hset,
      fun ⟨s, l, hl, hs⟩ ↦ ⟨⟨l, hl⟩, Subtype.ext hs⟩⟩

/-- Embedding a path complex whose paths have pairwise distinct vertices into a hyperdigraph. -/
def PathComplex.toHyperdigraph {V : Type*} [LinearOrder V] (P : PathComplex V)
    (hnodup : ∀ l ∈ P.paths, l.Nodup) : Hyperdigraph V where
  edgeSet :=
    Set.range fun l : P.paths ↦
      (directedHyperedgeEquivSeq V).symm ⟨l.1, P.nonempty' l.1 l.2, hnodup l.1 l.2⟩

/-- Membership characterization for `(P.toHyperdigraph hnodup).edgeSet`. -/
@[simp]
theorem PathComplex.mem_edgeSet_toHyperdigraph {V : Type*} [LinearOrder V]
    (P : PathComplex V) (hnodup : ∀ l ∈ P.paths, l.Nodup) (p : ℕ)
    (e : DirectedHyperedge V p) :
    ⟨p, e⟩ ∈ (P.toHyperdigraph hnodup).edgeSet ↔
      List.ofFn (permCellEquivEmbedding V p e) ∈ P.paths := by
  constructor
  · rintro ⟨⟨l, hl⟩, h⟩
    have h' := congrArg (fun x ↦ ((directedHyperedgeEquivSeq V x : NonemptyNodupSeq V) : List V)) h
    rw [Equiv.apply_symm_apply, directedHyperedgeEquivSeq_apply_val] at h'
    exact h' ▸ hl
  · intro he
    refine ⟨⟨_, he⟩, (directedHyperedgeEquivSeq V).injective ?_⟩
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    rfl

/-- Degree-`p` edge membership characterization for `PathComplex.toHyperdigraph`. -/
theorem PathComplex.mem_edgesInDegree_toHyperdigraph {V : Type*} [LinearOrder V]
    (P : PathComplex V) (hnodup : ∀ l ∈ P.paths, l.Nodup) (p : ℕ)
    (e : DirectedHyperedge V p) :
    e ∈ (P.toHyperdigraph hnodup).edgesInDegree p ↔
      List.ofFn (permCellEquivEmbedding V p e) ∈ P.paths :=
  P.mem_edgeSet_toHyperdigraph hnodup p e

/-- The hyperdigraph associated to an acyclic digraph via its path complex. -/
def Digraph.IsAcyclic.toHyperdigraph {V : Type*} [LinearOrder V] {D : _root_.Digraph V}
    (hD : D.IsAcyclic) : Hyperdigraph V :=
  (Digraph.toPathComplex D).toHyperdigraph fun _ hl ↦
    Digraph.IsAcyclic.nodup_mem_toPathComplex hD hl

end PathComplexes

/-! ### 2. GLMY path homology comparison -/

section PathHomologyComparison

/-- Ambient GLMY `p`-path chain module $\Lambda_p(V; R)$ freely generated by `(p + 1)`-tuples in
`V`. -/
abbrev PathChain (V : Type*) (R : Type*) [Semiring R] (p : ℕ) :=
  (Fin (p + 1) → V) →₀ R

/-- Boundary operator on `PathChain V R` deleting the `i`-th entry of each tuple with sign
`(-1)^i`. -/
def pathBoundary (V : Type*) (R : Type*) [Ring R] (p : ℕ) :
    PathChain V R (p + 1) →ₗ[R] PathChain V R p :=
  Finsupp.linearCombination R fun g ↦
    ∑ i : Fin (p + 2), (-1 : R) ^ (i : ℕ) • Finsupp.single (g ∘ i.succAbove) 1

/-- Boundary of a single `(p + 1)`-tuple with coefficient `a`. -/
@[simp]
theorem pathBoundary_single {V : Type*} (R : Type*) [Ring R] (p : ℕ)
    (g : Fin (p + 2) → V) (a : R) :
    pathBoundary V R p (Finsupp.single g a) =
      ∑ i : Fin (p + 2), (-1 : R) ^ (i : ℕ) • Finsupp.single (g ∘ i.succAbove) a := by
  have hc : ∀ j : ℕ, a * (-1 : R) ^ j = (-1) ^ j * a := fun j ↦
    ((Commute.neg_one_right a).pow_right j).eq
  simp only [pathBoundary, Finsupp.linearCombination_single, Finset.smul_sum, Finsupp.smul_single,
    smul_eq_mul, mul_one, hc]

/-- Nilpotency of `pathBoundary`. -/
theorem pathBoundary_comp_pathBoundary (V : Type*) (R : Type*) [Ring R] (p : ℕ) :
    (pathBoundary V R p).comp (pathBoundary V R (p + 1)) = 0 := by
  refine Finsupp.lhom_ext' fun g ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
    LinearMap.zero_apply, pathBoundary_single, map_sum, map_smul, Finset.smul_sum]
  have h := TauCeti.sum_neg_one_pow_smul_sum_neg_one_pow_smul_eq_zero
      (fun i j ↦ Finsupp.single ((g ∘ i.succAbove) ∘ j.succAbove) (1 : R)) fun i j hij ↦ by
    refine congrArg (fun f ↦ Finsupp.single f (1 : R)) ?_
    ext k
    change g (j.succ.succAbove (i.succAbove k)) = g (i.castSucc.succAbove (j.succAbove k))
    have hidx := Fin.succAbove_succAbove_succAbove_predAbove i.castSucc j k
    rw [Fin.succAbove_castSucc_of_le i j hij, Fin.predAbove_castSucc_of_le j i hij] at hidx
    exact congrArg g hidx
  simp_rw [← Int.cast_smul_eq_zsmul R] at h
  simpa only [Int.cast_pow, Int.cast_neg, Int.cast_one, Finset.smul_sum] using h

/-- Allowed `p`-path submodule $\mathcal{A}_p(P; R) \le \Lambda_p(V; R)$. -/
def pathChainSubmodule {V : Type*} (P : PathComplex V) (R : Type*) [Ring R] (p : ℕ) :
    Submodule R (PathChain V R p) :=
  AlgebraicTopology.subsetSpan R (fun q ↦ {g : Fin (q + 1) → V | List.ofFn g ∈ P.paths}) p

/-- Infimum $\partial$-invariant path submodule $\Omega_p(P; R)$ of a path complex `P`. -/
def pathInfSubmodule {V : Type*} (P : PathComplex V) (R : Type*) [Ring R] (p : ℕ) :
    Submodule R (PathChain V R p) :=
  AlgebraicTopology.infSubmodule (pathChainSubmodule P R) (pathBoundary V R) p

/-- GLMY path homology $H_p^{\mathrm{path}}(P; R)$ for path complexes on `V`. -/
abbrev PathHomology {V : Type*} (P : PathComplex V) (R : Type*) [Ring R] (p : ℕ) :=
  AlgebraicTopology.InfHomology (pathChainSubmodule P R) (pathBoundary V R)
    (pathBoundary_comp_pathBoundary V R) p

/-- Canonical `R`-linear embedding of sequence chains `SeqChain V R p` into path chains
`PathChain V R p`. -/
def seqToPathChain (V : Type*) [LinearOrder V] (R : Type*) [Ring R] (p : ℕ) :
    SeqChain V R p →ₗ[R] PathChain V R p :=
  Finsupp.lmapDomain R R fun e ↦ ⇑(permCellEquivEmbedding V p e)

/-- `seqToPathChain V R p` is injective. -/
theorem seqToPathChain_injective (V : Type*) [LinearOrder V] (R : Type*) [Ring R] (p : ℕ) :
    Function.Injective (seqToPathChain V R p) :=
  Finsupp.mapDomain_injective fun _ _ heq ↦
    (permCellEquivEmbedding V p).injective (DFunLike.coe_injective heq)

/-- `seqToPathChain` commutes with the boundary operators `seqBoundary` and `pathBoundary`. -/
theorem pathBoundary_comp_seqToPathChain (V : Type*) [LinearOrder V] (R : Type*) [Ring R]
    (p : ℕ) :
    (pathBoundary V R p).comp (seqToPathChain V R (p + 1)) =
      (seqToPathChain V R p).comp (seqBoundary V R p) := by
  refine Finsupp.lhom_ext' fun e ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, seqToPathChain,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, pathBoundary_single, seqBoundary_single,
    map_sum, map_smul, permCellEquivEmbedding_seqFace]
  rfl

/-- Image of `hyperdigraphChainSubmodule (P.toHyperdigraph hnodup) R p` under `seqToPathChain`
equals `pathChainSubmodule P R p`. -/
theorem map_hyperdigraphChainSubmodule_toHyperdigraph {V : Type*} [LinearOrder V]
    (P : PathComplex V) (hnodup : ∀ l ∈ P.paths, l.Nodup) (R : Type*) [Ring R] (p : ℕ) :
    (hyperdigraphChainSubmodule (P.toHyperdigraph hnodup) R p).map (seqToPathChain V R p) =
      pathChainSubmodule P R p := by
  have h1 : hyperdigraphChainSubmodule (P.toHyperdigraph hnodup) R p =
      Finsupp.supported R R ((P.toHyperdigraph hnodup).edgesInDegree p) := by
    rw [hyperdigraphChainSubmodule_def, AlgebraicTopology.subsetSpan_def,
      Finsupp.supported_eq_span_single]
  have h2 : pathChainSubmodule P R p =
      Finsupp.supported R R {g : Fin (p + 1) → V | List.ofFn g ∈ P.paths} := by
    rw [pathChainSubmodule, AlgebraicTopology.subsetSpan_def, Finsupp.supported_eq_span_single]
  rw [h1, h2, seqToPathChain, Finsupp.lmapDomain_supported]
  congr 1
  ext g
  simp only [Set.mem_image, Hyperdigraph.mem_edgesInDegree_iff,
    PathComplex.mem_edgeSet_toHyperdigraph, Set.mem_ofPred_eq]
  refine ⟨fun ⟨_, he, hge⟩ ↦ hge ▸ he, fun hg ↦ ?_⟩
  have hinj : Function.Injective g := List.nodup_ofFn.mp (hnodup (List.ofFn g) hg)
  refine ⟨(permCellEquivEmbedding V p).symm ⟨g, hinj⟩, ?_, by simp⟩
  simpa using hg

/-- Image of `hyperdigraphInfSubmodule (P.toHyperdigraph hnodup) R p` under `seqToPathChain` equals
`pathInfSubmodule P R p`. -/
theorem map_hyperdigraphInfSubmodule_toHyperdigraph {V : Type*} [LinearOrder V]
    (P : PathComplex V) (hnodup : ∀ l ∈ P.paths, l.Nodup) (R : Type*) [Ring R] (p : ℕ) :
    (hyperdigraphInfSubmodule (P.toHyperdigraph hnodup) R p).map (seqToPathChain V R p) =
      pathInfSubmodule P R p := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    intro x hx
    exact (AlgebraicTopology.infMap (seqToPathChain V R)
      (pathBoundary_comp_seqToPathChain V R)
      (fun k ↦ (map_hyperdigraphChainSubmodule_toHyperdigraph P hnodup R k).le) p ⟨x, hx⟩).2
  · cases p with
    | zero => exact (map_hyperdigraphChainSubmodule_toHyperdigraph P hnodup R 0).symm.le
    | succ m =>
      rintro y ⟨hyF, hyd⟩
      rw [← map_hyperdigraphChainSubmodule_toHyperdigraph P hnodup R (m + 1)] at hyF
      rw [← map_hyperdigraphChainSubmodule_toHyperdigraph P hnodup R m] at hyd
      rcases hyF with ⟨x, hxF, rfl⟩
      rcases hyd with ⟨z, hzF, hz⟩
      refine ⟨x, ⟨hxF, ?_⟩, rfl⟩
      have hcomm : seqToPathChain V R m (seqBoundary V R m x) =
          pathBoundary V R m (seqToPathChain V R (m + 1) x) :=
        (congrArg (fun f ↦ f x) (pathBoundary_comp_seqToPathChain V R m)).symm
      rw [← hcomm] at hz
      have hbd : seqBoundary V R m x = z := (seqToPathChain_injective V R m hz).symm
      change seqBoundary V R m x ∈ hyperdigraphChainSubmodule (P.toHyperdigraph hnodup) R m
      rw [hbd]
      exact hzF

/-- Linear equivalence between `hyperdigraphInfSubmodule (P.toHyperdigraph hnodup) R p` and
`pathInfSubmodule P R p`. -/
def hyperdigraphPathInfEquiv {V : Type*} [LinearOrder V] (P : PathComplex V)
    (hnodup : ∀ l ∈ P.paths, l.Nodup) (R : Type*) [Ring R] (p : ℕ) :
    hyperdigraphInfSubmodule (P.toHyperdigraph hnodup) R p ≃ₗ[R] pathInfSubmodule P R p :=
  LinearEquiv.ofBijective
    (AlgebraicTopology.infMap (seqToPathChain V R) (pathBoundary_comp_seqToPathChain V R)
      (fun k ↦ (map_hyperdigraphChainSubmodule_toHyperdigraph P hnodup R k).le) p)
    ⟨fun _ _ hxy ↦ Subtype.ext (seqToPathChain_injective V R p (congrArg Subtype.val hxy)),
     fun ⟨y, hy⟩ ↦ by
       have hy' : y ∈ (hyperdigraphInfSubmodule (P.toHyperdigraph hnodup) R p).map
           (seqToPathChain V R p) :=
         (map_hyperdigraphInfSubmodule_toHyperdigraph P hnodup R p).symm ▸ hy
       rcases hy' with ⟨x, hx, rfl⟩
       exact ⟨⟨x, hx⟩, rfl⟩⟩

/-- When every path in `P` has pairwise distinct vertices, the embedded hyperdigraph homology of
`P.toHyperdigraph hnodup` is canonically isomorphic to the GLMY path homology of `P`. -/
def hyperdigraphPathHomologyEquiv {V : Type*} [LinearOrder V] (P : PathComplex V)
    (hnodup : ∀ l ∈ P.paths, l.Nodup) (R : Type*) [Ring R] (p : ℕ) :
    HyperdigraphEmbeddedHomology (P.toHyperdigraph hnodup) R p ≃ₗ[R] PathHomology P R p := by
  let hdH := seqBoundary_comp_seqBoundary V R
  let hdP := pathBoundary_comp_pathBoundary V R
  let hcomm := pathBoundary_comp_seqToPathChain V R
  let hle : ∀ k, (hyperdigraphChainSubmodule (P.toHyperdigraph hnodup) R k).map
      (seqToPathChain V R k) ≤ pathChainSubmodule P R k :=
    fun k ↦ (map_hyperdigraphChainSubmodule_toHyperdigraph P hnodup R k).le
  let kEquiv :
      LinearMap.ker (AlgebraicTopology.infOutBoundary
        (hyperdigraphChainSubmodule (P.toHyperdigraph hnodup) R) (seqBoundary V R) hdH p) ≃ₗ[R]
      LinearMap.ker (AlgebraicTopology.infOutBoundary
        (pathChainSubmodule P R) (pathBoundary V R) hdP p) :=
    LinearEquiv.ofBijective (AlgebraicTopology.infCycleMap hdH hdP (seqToPathChain V R) hcomm hle p)
      ⟨fun _ _ hxy ↦ Subtype.ext <| Subtype.ext <| seqToPathChain_injective V R p <|
          congrArg (fun z ↦ (z.1 : PathChain V R p)) hxy,
       fun ⟨⟨y, hy⟩, hyker⟩ ↦ by
         obtain ⟨⟨x, hx⟩, hxy⟩ := (hyperdigraphPathInfEquiv P hnodup R p).surjective ⟨y, hy⟩
         refine ⟨⟨⟨x, hx⟩, ?_⟩, Subtype.ext hxy⟩
         cases p with
         | zero => exact LinearMap.mem_ker.mpr rfl
         | succ m =>
           rw [AlgebraicTopology.mem_ker_infOutBoundary_succ] at hyker ⊢
           apply (hyperdigraphPathInfEquiv P hnodup R m).injective
           have hc :
               (hyperdigraphPathInfEquiv P hnodup R m)
                 (AlgebraicTopology.infBoundary _ _ hdH m ⟨x, hx⟩) =
               AlgebraicTopology.infBoundary _ _ hdP m
                 ((hyperdigraphPathInfEquiv P hnodup R (m + 1)) ⟨x, hx⟩) :=
             Subtype.ext (congrArg (fun f ↦ f x) (hcomm m)).symm
           have hy0 : (AlgebraicTopology.infBoundary (pathChainSubmodule P R) (pathBoundary V R)
               hdP m ⟨y, hy⟩ : PathChain V R m) = 0 := congrArg Subtype.val hyker
           have hxy0 : (hyperdigraphPathInfEquiv P hnodup R (m + 1) ⟨x, hx⟩ :
               PathChain V R (m + 1)) = y :=
             congrArg Subtype.val hxy
           apply Subtype.ext
           calc
             ((hyperdigraphPathInfEquiv P hnodup R m
                 (AlgebraicTopology.infBoundary _ _ hdH m ⟨x, hx⟩) : pathInfSubmodule P R m) :
                   PathChain V R m)
                 = pathBoundary V R m (seqToPathChain V R (m + 1) x) :=
               (congrArg (fun f ↦ f x) (hcomm m)).symm
             _ = pathBoundary V R m y := by
               change pathBoundary V R m (hyperdigraphPathInfEquiv P hnodup R (m + 1) ⟨x, hx⟩ :
                 PathChain V R (m + 1)) = _
               rw [hxy0]
             _ = 0 := hy0⟩
  refine Submodule.Quotient.equiv _ _ kEquiv ?_
  ext ⟨⟨y, hy⟩, hyker⟩
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range,
    LinearEquiv.coe_coe]
  constructor
  · rintro ⟨⟨⟨x, hx⟩, _⟩, ⟨w, hw⟩, hxy⟩
    have hw_mem : w.1 ∈ hyperdigraphInfSubmodule (P.toHyperdigraph hnodup) R (p + 1) := w.2
    let w' : AlgebraicTopology.infSubmodule (pathChainSubmodule P R) (pathBoundary V R)
        (p + 1) :=
      ⟨((hyperdigraphPathInfEquiv P hnodup R (p + 1)) ⟨w.1, hw_mem⟩ : PathChain V R (p + 1)),
        ((hyperdigraphPathInfEquiv P hnodup R (p + 1)) ⟨w.1, hw_mem⟩).2⟩
    refine ⟨(hyperdigraphPathInfEquiv P hnodup R (p + 1)) ⟨w.1, hw_mem⟩, Subtype.ext ?_⟩
    have hbd := (congrArg (fun f ↦ f w.1) (hcomm p)).symm
    dsimp only [LinearMap.comp_apply] at hbd
    have hxy' : seqToPathChain V R p x = y := congrArg (fun z ↦ (z.1 : PathChain V R p)) hxy
    have hw' : seqBoundary V R p w.1 = x := by
      simpa [AlgebraicTopology.coe_infBoundary] using congrArg Subtype.val hw
    change (AlgebraicTopology.infBoundary (pathChainSubmodule P R) (pathBoundary V R) hdP p w' :
        PathChain V R p) = y
    rw [AlgebraicTopology.coe_infBoundary]
    have hmap : (w' : PathChain V R (p + 1)) = seqToPathChain V R (p + 1) w.1 := rfl
    rw [hmap, ← hbd, hw', hxy']
  · rintro ⟨w', hw'⟩
    obtain ⟨w, rfl⟩ := (hyperdigraphPathInfEquiv P hnodup R (p + 1)).surjective w'
    let b := AlgebraicTopology.infBoundary _ _ hdH p w
    have hbker : b ∈ LinearMap.ker (AlgebraicTopology.infOutBoundary
        (hyperdigraphChainSubmodule (P.toHyperdigraph hnodup) R) (seqBoundary V R) hdH p) :=
      LinearMap.mem_ker.mpr <| congrArg (fun f ↦ f w)
        (AlgebraicTopology.infOutBoundary_comp_infBoundary
          (hyperdigraphChainSubmodule (P.toHyperdigraph hnodup) R) (seqBoundary V R) hdH p)
    refine ⟨⟨b, hbker⟩, ⟨w, rfl⟩, Subtype.ext <| Subtype.ext ?_⟩
    exact (congrArg (fun f ↦ f w.1) (hcomm p)).symm.trans (congrArg Subtype.val hw')

end PathHomologyComparison

end Papers.arxiv_2304_00345
