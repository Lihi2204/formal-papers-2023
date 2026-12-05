module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Kirsch, JD Nir, "A Localized
   Approach to Generalized Turán Problems", arXiv:2301.05678 (v2),
   https://arxiv.org/abs/2301.05678v2, DOI: https://doi.org/10.37236/12132. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Papers.arxiv_2301_05678.Defs

import PaperLib.Combinatorics.ExtremalGraphTheory.EdgeGeneralizedTuran
import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosGallaiCliques
import PaperLib.Combinatorics.ExtremalGraphTheory.ZykovSymmetrization
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Path Size Function and Longest-Path Cycle/Endpoint Dichotomy

This module formalizes the localized path-length size function $\beta_G(T)$ and the reusable
connected longest-path cycle/endpoint dichotomy from Section 4 ("Weighting by Maximum Path
Length") of Kirsch and Nir's localized approach to generalized Turán problems
(`arXiv:2301.05678v2`), proved under standard Lean axioms.

## Main declarations

* Path size function $\beta_G(T)$: `cliqueMaxPathLength`, `cliqueMaxPathLength_def`,
  `exists_subgraph_iso_pathGraph_iff_exists_isPath`,
  `exists_subgraph_iso_pathGraph_iff_exists_copy`, `cliqueMaxPathLength_eq_sSup_isPath`,
  `cliqueMaxPathLength_eq_sSup_copy`, `le_cliqueMaxPathLength_of_isPath`,
  `cliqueMaxPathLength_le_card_sub_one`, `sub_one_le_cliqueMaxPathLength`,
  `exists_isPath_length_eq_cliqueMaxPathLength`,
  `exists_subgraph_iso_pathGraph_cliqueMaxPathLength`, `cliqueMaxPathLength_mono`,
  `cliqueMaxPathLength_map_iso`, `cliqueMaxPathLength_induce_le`,
  `cliqueMaxPathLength_induce_connectedComponent_supp`,
  `cliqueMaxPathLength_le_of_free_pathGraph`, `cliqueMaxPathLength_top`.
* Connected longest-path cycle/endpoint dichotomy:
  `forall_mem_support_of_longest_isPath_of_isCycle`,
  `exists_isCycle_or_degree_add_degree_le_of_longest_isPath`,
  `exists_spanning_isPath_or_longest_isPath`,
  `cliqueMaxPathLength_eq_card_sub_one_of_spanning_isPath`,
  `cliqueMaxPathLength_le_of_forall_isPath_length_le`,
  `cliqueMaxPathLength_eq_of_longest_isPath_of_mem`,
  `card_filter_mem_cliqueFinset_le_choose_degree`.
* Concrete witnesses: `cliqueMaxPathLength_top_fin_four_witness`,
  `cliqueMaxPathLength_pathGraph_four_witness`.

## Source correspondence

From `version2.tex`, §4 (`sec:paths`, lines 292–455):
* Definition 4.1 (lines 295–298): `cliqueMaxPathLength` and basic characterizations.
* `case:cycle` & `case:nocycle` (lines 331–350) and `case:cycle_edge` & `case:nocycle_edge`
  (lines 423–440): `forall_mem_support_of_longest_isPath_of_isCycle`,
  `exists_isCycle_or_degree_add_degree_le_of_longest_isPath`,
  `exists_spanning_isPath_or_longest_isPath`,
  `cliqueMaxPathLength_eq_card_sub_one_of_spanning_isPath`,
  `cliqueMaxPathLength_le_of_forall_isPath_length_le`,
  `cliqueMaxPathLength_eq_of_longest_isPath_of_mem`,
  `card_filter_mem_cliqueFinset_le_choose_degree`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_05678

open Finset SimpleGraph

/-! ### 1. Path Size Function $\beta_G(T)$ -/

section PathSizeFunction

variable {V W : Type*}

private lemma exists_spanning_isPath_pathGraph :
    ∀ k : ℕ, ∃ (v : Fin (k + 1)) (p : (pathGraph (k + 1)).Walk 0 v),
      p.IsPath ∧ p.length = k ∧ ∀ i : Fin (k + 1), i ∈ p.support
  | 0 => ⟨0, .nil, .nil, rfl, fun i ↦ by fin_cases i; simp⟩
  | k + 1 => by
    obtain ⟨v, p, hp, hlen, hsupp⟩ := exists_spanning_isPath_pathGraph k
    let succHom : pathGraph (k + 1) →g pathGraph (k + 2) :=
      { toFun := Fin.succ
        map_rel' := fun {a b} h ↦ by
          rw [pathGraph_adj] at h ⊢; simp only [Fin.val_succ]; omega }
    let q : (pathGraph (k + 2)).Walk (Fin.succ 0) (Fin.succ v) := p.map succHom
    have hq : q.IsPath := hp.map (Fin.succ_injective _)
    have h0_notMem : (0 : Fin (k + 2)) ∉ q.support := by
      rw [Walk.support_map, List.mem_map]; rintro ⟨x, _, hx⟩; exact Fin.succ_ne_zero x hx
    have hadj01 : (pathGraph (k + 2)).Adj 0 (Fin.succ 0) := by rw [pathGraph_adj]; left; simp
    have hlen' : (Walk.cons hadj01 q).length = k + 1 := by
      rw [Walk.length_cons, Walk.length_map, hlen]
    refine ⟨Fin.succ v, Walk.cons hadj01 q, hq.cons h0_notMem, hlen', fun i ↦ ?_⟩
    induction i using Fin.cases with
    | zero => simp
    | succ j =>
      rw [Walk.support_cons, List.mem_cons]; right
      rw [Walk.support_map, List.mem_map]; exact ⟨j, hsupp j, rfl⟩

/-- Equivalence between containing `T` in a subgraph isomorphic to `pathGraph (k + 1)` and
containing `T` in the support of a path of length `k`. -/
theorem exists_subgraph_iso_pathGraph_iff_exists_isPath (G : SimpleGraph V) (T : Finset V)
    (k : ℕ) :
    (∃ S : G.Subgraph, Nonempty (pathGraph (k + 1) ≃g S.coe) ∧ (T : Set V) ⊆ S.verts) ↔
      ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = k ∧ ∀ x ∈ T, x ∈ p.support := by
  classical
  constructor
  · rintro ⟨S, ⟨e⟩, hTS⟩
    let f : Copy (pathGraph (k + 1)) G := S.coeCopy.comp e.toCopy
    obtain ⟨v₀, p₀, hp₀, hlen₀, hsupp₀⟩ := exists_spanning_isPath_pathGraph k
    refine ⟨f 0, f v₀, p₀.map f.toHom, hp₀.map f.injective, by rw [Walk.length_map, hlen₀],
      fun x hx ↦ ?_⟩
    have hxS : x ∈ S.verts := hTS hx
    have hfx : f (e.symm ⟨x, hxS⟩) = x := by
      change S.hom (e (e.symm ⟨x, hxS⟩)) = x; rw [e.apply_symm_apply]; rfl
    rw [Walk.support_map, List.mem_map]
    exact ⟨e.symm ⟨x, hxS⟩, hsupp₀ _, hfx⟩
  · rintro ⟨_, _, p, hp, rfl, hTp⟩
    exact ⟨p.toSubgraph, ⟨hp.pathGraphIsoToSubgraph⟩,
      fun x hx ↦ p.mem_verts_toSubgraph.mpr (hTp x hx)⟩

/-- Equivalence between subgraph copies and `SimpleGraph.Copy` of `pathGraph (k + 1)` covering
`T`. -/
theorem exists_subgraph_iso_pathGraph_iff_exists_copy (G : SimpleGraph V) (T : Finset V) (k : ℕ) :
    (∃ S : G.Subgraph, Nonempty (pathGraph (k + 1) ≃g S.coe) ∧ (T : Set V) ⊆ S.verts) ↔
      ∃ f : Copy (pathGraph (k + 1)) G, (T : Set V) ⊆ Set.range f := by
  constructor
  · rintro ⟨S, ⟨e⟩, hTS⟩
    refine ⟨S.coeCopy.comp e.toCopy, fun x hx ↦ ⟨e.symm ⟨x, hTS hx⟩, ?_⟩⟩
    change S.hom (e (e.symm ⟨x, hTS hx⟩)) = x; rw [e.apply_symm_apply]; rfl
  · rintro ⟨f, hTf⟩
    refine ⟨f.toSubgraph, ⟨f.isoToSubgraph⟩, fun x hx ↦ ?_⟩
    obtain ⟨i, rfl⟩ := hTf hx; exact ⟨i, Set.mem_univ i, rfl⟩

/-- The localized path size invariant $\beta_G(T)$, defined on a graph `G` and vertex finset `T`
as the supremum of `k` for which `T` is contained in a subgraph of `G` isomorphic to
`pathGraph (k + 1)`. -/
noncomputable def cliqueMaxPathLength (G : SimpleGraph V) (T : Finset V) : ℕ :=
  sSup {k : ℕ | ∃ S : G.Subgraph, Nonempty (pathGraph (k + 1) ≃g S.coe) ∧ (T : Set V) ⊆ S.verts}

/-- Definitional unfolding of `cliqueMaxPathLength`. -/
theorem cliqueMaxPathLength_def (G : SimpleGraph V) (T : Finset V) :
    cliqueMaxPathLength G T = sSup {k : ℕ | ∃ S : G.Subgraph,
      Nonempty (pathGraph (k + 1) ≃g S.coe) ∧ (T : Set V) ⊆ S.verts} := by rfl

/-- Walk characterization of `cliqueMaxPathLength`. -/
theorem cliqueMaxPathLength_eq_sSup_isPath (G : SimpleGraph V) (T : Finset V) :
    cliqueMaxPathLength G T = sSup {k : ℕ | ∃ (u v : V) (p : G.Walk u v),
      p.IsPath ∧ p.length = k ∧ ∀ x ∈ T, x ∈ p.support} := by
  rw [cliqueMaxPathLength_def]; congr 1; ext k
  exact exists_subgraph_iso_pathGraph_iff_exists_isPath G T k

/-- `SimpleGraph.Copy` characterization of `cliqueMaxPathLength`. -/
theorem cliqueMaxPathLength_eq_sSup_copy (G : SimpleGraph V) (T : Finset V) :
    cliqueMaxPathLength G T =
      sSup {k : ℕ | ∃ f : Copy (pathGraph (k + 1)) G, (T : Set V) ⊆ Set.range f} := by
  rw [cliqueMaxPathLength_def]; congr 1; ext k
  exact exists_subgraph_iso_pathGraph_iff_exists_copy G T k

private lemma bddAbove_cliqueMaxPathLength_set [Finite V] (G : SimpleGraph V) (T : Finset V) :
    BddAbove {k : ℕ | ∃ S : G.Subgraph,
      Nonempty (pathGraph (k + 1) ≃g S.coe) ∧ (T : Set V) ⊆ S.verts} := by
  let _ := Fintype.ofFinite V
  refine ⟨Fintype.card V - 1, fun k hk ↦ ?_⟩
  obtain ⟨f, -⟩ := (exists_subgraph_iso_pathGraph_iff_exists_copy G T k).mp hk
  have hle := Fintype.card_le_of_embedding f.toEmbedding; rw [Fintype.card_fin] at hle; omega

/-- Every path `p` in `G` containing `T` has length at most `cliqueMaxPathLength G T`. -/
theorem le_cliqueMaxPathLength_of_isPath [Finite V] {G : SimpleGraph V} {T : Finset V}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) (hTp : ∀ x ∈ T, x ∈ p.support) :
    p.length ≤ cliqueMaxPathLength G T :=
  le_csSup (bddAbove_cliqueMaxPathLength_set G T)
    ((exists_subgraph_iso_pathGraph_iff_exists_isPath G T p.length).mpr ⟨u, v, p, hp, rfl, hTp⟩)

/-- For any finite graph `G` and `T : Finset V`, `cliqueMaxPathLength G T` is at most
`Fintype.card V - 1`. -/
theorem cliqueMaxPathLength_le_card_sub_one [Fintype V] (G : SimpleGraph V) (T : Finset V) :
    cliqueMaxPathLength G T ≤ Fintype.card V - 1 := by
  rw [cliqueMaxPathLength_def]
  by_cases hne : {k : ℕ | ∃ S : G.Subgraph,
      Nonempty (pathGraph (k + 1) ≃g S.coe) ∧ (T : Set V) ⊆ S.verts}.Nonempty
  · refine csSup_le hne fun k hk ↦ ?_
    obtain ⟨f, -⟩ := (exists_subgraph_iso_pathGraph_iff_exists_copy G T k).mp hk
    have hle := Fintype.card_le_of_embedding f.toEmbedding; rw [Fintype.card_fin] at hle; omega
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]; exact Nat.zero_le _

private lemma mem_cliqueMaxPathLength_set_of_isNClique {G : SimpleGraph V} {t : ℕ} {T : Finset V}
    (ht : 1 ≤ t) (hT : G.IsNClique t T) : t - 1 ∈ {k : ℕ | ∃ S : G.Subgraph,
      Nonempty (pathGraph (k + 1) ≃g S.coe) ∧ (T : Set V) ⊆ S.verts} := by
  classical
  let e : Fin ((t - 1) + 1) ≃ ↥T := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, hT.card_eq, Nat.sub_add_cancel ht])).symm
  let f : Copy (pathGraph ((t - 1) + 1)) G :=
    { toHom := { toFun := fun i ↦ (e i).1, map_rel' := fun {a b} hab ↦
        hT.isClique (e a).2 (e b).2 (Subtype.coe_ne_coe.mpr (e.injective.ne hab.ne)) }
      injective' := fun _ _ h ↦ e.injective (Subtype.ext h) }
  exact (exists_subgraph_iso_pathGraph_iff_exists_copy G T (t - 1)).mpr
    ⟨f, fun x hx ↦ ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩⟩

/-- Any `t`-clique `T` in `G` satisfies `t - 1 ≤ cliqueMaxPathLength G T`. -/
theorem sub_one_le_cliqueMaxPathLength [Finite V] {G : SimpleGraph V} {t : ℕ} {T : Finset V}
    (hT : G.IsNClique t T) : t - 1 ≤ cliqueMaxPathLength G T := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact Nat.zero_le _
  · exact le_csSup (bddAbove_cliqueMaxPathLength_set G T)
      (mem_cliqueMaxPathLength_set_of_isNClique ht hT)

/-- Attainment of `cliqueMaxPathLength G T` by a path when `T` is a `t`-clique (`1 ≤ t`). -/
theorem exists_isPath_length_eq_cliqueMaxPathLength [Finite V] {G : SimpleGraph V} {t : ℕ}
    {T : Finset V} (ht : 1 ≤ t) (hT : G.IsNClique t T) :
    ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = cliqueMaxPathLength G T ∧
      ∀ x ∈ T, x ∈ p.support :=
  (exists_subgraph_iso_pathGraph_iff_exists_isPath G T (cliqueMaxPathLength G T)).mp <|
    Nat.sSup_mem ⟨t - 1, mem_cliqueMaxPathLength_set_of_isNClique ht hT⟩
      (bddAbove_cliqueMaxPathLength_set G T)

/-- Attainment of `cliqueMaxPathLength G T` by a subgraph isomorphic to
`pathGraph (cliqueMaxPathLength G T + 1)` when `T` is a `t`-clique (`1 ≤ t`). -/
theorem exists_subgraph_iso_pathGraph_cliqueMaxPathLength [Finite V] {G : SimpleGraph V} {t : ℕ}
    {T : Finset V} (ht : 1 ≤ t) (hT : G.IsNClique t T) : ∃ S : G.Subgraph,
      Nonempty (pathGraph (cliqueMaxPathLength G T + 1) ≃g S.coe) ∧ (T : Set V) ⊆ S.verts :=
  Nat.sSup_mem ⟨t - 1, mem_cliqueMaxPathLength_set_of_isNClique ht hT⟩
    (bddAbove_cliqueMaxPathLength_set G T)

/-- Monotonicity of `cliqueMaxPathLength` with respect to subgraph inclusion `G₁ ≤ G₂`. -/
theorem cliqueMaxPathLength_mono [Finite V] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    (T : Finset V) : cliqueMaxPathLength G₁ T ≤ cliqueMaxPathLength G₂ T := by
  rw [cliqueMaxPathLength_eq_sSup_copy]
  by_cases hne : {k : ℕ | ∃ f : Copy (pathGraph (k + 1)) G₁, (T : Set V) ⊆ Set.range f}.Nonempty
  · exact csSup_le hne fun k ⟨f, hTf⟩ ↦ le_csSup (bddAbove_cliqueMaxPathLength_set G₂ T)
      ((exists_subgraph_iso_pathGraph_iff_exists_copy G₂ T k).mpr
        ⟨(Copy.ofLE G₁ G₂ hle).comp f, hTf⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]; exact Nat.zero_le _

/-- Graph isomorphisms preserve `cliqueMaxPathLength`. -/
theorem cliqueMaxPathLength_map_iso {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂)
    (T : Finset V) :
    cliqueMaxPathLength G₂ (T.map e.toEquiv.toEmbedding) = cliqueMaxPathLength G₁ T := by
  rw [cliqueMaxPathLength_eq_sSup_copy, cliqueMaxPathLength_eq_sSup_copy]; congr 1; ext k
  refine ⟨fun ⟨f, hTf⟩ ↦ ⟨e.symm.toCopy.comp f, fun x hx ↦ ?_⟩,
    fun ⟨f, hTf⟩ ↦ ⟨e.toCopy.comp f, fun y hy ↦ ?_⟩⟩
  · obtain ⟨i, hi⟩ := hTf (Finset.mem_coe.mpr (mem_map_of_mem e.toEquiv.toEmbedding hx))
    exact ⟨i, by change e.symm (f i) = x; rw [show f i = e x from hi, e.symm_apply_apply]⟩
  · rcases mem_map.mp (Finset.mem_coe.mp hy) with ⟨x, hx, rfl⟩
    obtain ⟨i, rfl⟩ := hTf hx; exact ⟨i, rfl⟩

/-- Induced-subgraph monotonicity of `cliqueMaxPathLength`. -/
theorem cliqueMaxPathLength_induce_le [Finite V] (G : SimpleGraph V) (S : Set V)
    (T : Finset S) : cliqueMaxPathLength (G.induce S) T ≤
      cliqueMaxPathLength G (T.map (Function.Embedding.subtype _)) := by
  rw [cliqueMaxPathLength_eq_sSup_isPath]
  by_cases hne : {k : ℕ | ∃ (u v : S) (p : (G.induce S).Walk u v),
      p.IsPath ∧ p.length = k ∧ ∀ x ∈ T, x ∈ p.support}.Nonempty
  · refine csSup_le hne fun k ⟨_, _, p, hp, hlen, hTp⟩ ↦ ?_
    have hpG : (p.map (Embedding.induce S).toHom).IsPath := hp.map Subtype.val_injective
    have hle := le_cliqueMaxPathLength_of_isPath (T := T.map (Function.Embedding.subtype _)) hpG
      fun y hy ↦ by
        rcases mem_map.mp hy with ⟨x, hx, rfl⟩
        rw [Walk.support_map, List.mem_map]; exact ⟨x, hTp x hx, rfl⟩
    rwa [Walk.length_map, hlen] at hle
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]; exact Nat.zero_le _

/-- Connected-component invariance of `cliqueMaxPathLength`: for any connected component `C` of
`G` and any nonempty vertex finset `T` inside `C.supp`, `cliqueMaxPathLength` in `G.induce C.supp`
equals `cliqueMaxPathLength` in `G`. -/
theorem cliqueMaxPathLength_induce_connectedComponent_supp [Finite V] (G : SimpleGraph V)
    (C : G.ConnectedComponent) {T : Finset C.supp} (hT : T.Nonempty) :
    cliqueMaxPathLength (G.induce C.supp) T =
      cliqueMaxPathLength G (T.map (Function.Embedding.subtype _)) := by
  refine le_antisymm (cliqueMaxPathLength_induce_le G C.supp T) ?_
  rw [cliqueMaxPathLength_eq_sSup_isPath]
  by_cases hne : {k : ℕ | ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = k ∧
      ∀ x ∈ T.map (Function.Embedding.subtype _), x ∈ p.support}.Nonempty
  · refine csSup_le hne fun k ⟨u, _, p, hp, hlen, hTp⟩ ↦ ?_
    obtain ⟨x₀, hx₀⟩ := hT
    have huC : u ∈ C.supp := ConnectedComponent.mem_supp_iff _ _ |>.mpr <|
      (ConnectedComponent.sound (Walk.reachable_of_mem_support p.start_mem_support
        (hTp x₀.1 (mem_map_of_mem _ hx₀)))).trans ((ConnectedComponent.mem_supp_iff _ _).mp x₀.2)
    let q := p.induce C.supp fun z hz ↦ C.mem_supp_of_mem_walk_support huC hz
    have hmap_eq : q.map (Embedding.induce C.supp).toHom = p := by simp [q]
    have hq_path : q.IsPath :=
      Walk.IsPath.of_map (f := (Embedding.induce C.supp).toHom) (by rwa [hmap_eq])
    have hTq : ∀ x ∈ T, x ∈ q.support := fun x hx ↦ by
      have hmem : x.1 ∈ (q.map (Embedding.induce C.supp).toHom).support := by
        rw [hmap_eq]; exact hTp x.1 (mem_map_of_mem _ hx)
      rcases List.mem_map.mp (Walk.support_map .. ▸ hmem) with ⟨y, hy, hyx⟩
      rwa [Subtype.ext hyx] at hy
    have hq_len : q.length = k :=
      (Walk.length_map .. ▸ congrArg Walk.length hmap_eq).trans hlen
    exact hq_len ▸ le_cliqueMaxPathLength_of_isPath hq_path hTq
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]; exact Nat.zero_le _

/-- In any `(pathGraph (r + 1))`-free finite graph `G`, every finset `T` satisfies
`cliqueMaxPathLength G T ≤ r - 1`. -/
theorem cliqueMaxPathLength_le_of_free_pathGraph [Finite V] {G : SimpleGraph V} {r : ℕ}
    (hfree : (pathGraph (r + 1)).Free G) (T : Finset V) : cliqueMaxPathLength G T ≤ r - 1 := by
  let _ := Fintype.ofFinite V
  rw [cliqueMaxPathLength_eq_sSup_copy]
  by_cases hne : {k : ℕ | ∃ f : Copy (pathGraph (k + 1)) G, (T : Set V) ⊆ Set.range f}.Nonempty
  · refine csSup_le hne fun k ⟨f, _⟩ ↦ ?_
    by_contra hgt; have hrk : r + 1 ≤ k + 1 := by omega
    exact hfree ⟨f.comp
      { toHom := { toFun := Fin.castLE hrk
                   map_rel' := fun {_ _} h ↦ by rw [pathGraph_adj] at h ⊢; simpa using h }
        injective' := Fin.castLE_injective hrk }⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]; exact Nat.zero_le _

/-- In the complete graph `⊤ : SimpleGraph V`, every finset `T` satisfies
`cliqueMaxPathLength (⊤ : SimpleGraph V) T = Fintype.card V - 1`. -/
@[simp, grind =]
theorem cliqueMaxPathLength_top [Fintype V] (T : Finset V) :
    cliqueMaxPathLength (⊤ : SimpleGraph V) T = Fintype.card V - 1 := by
  classical
  refine le_antisymm (cliqueMaxPathLength_le_card_sub_one _ T) ?_
  by_cases hne : Nonempty V
  · have hcl : (⊤ : SimpleGraph V).IsNClique (Fintype.card V) univ :=
      (⊤ : SimpleGraph V).isNClique_iff.mpr ⟨fun _ _ _ _ h ↦ h, card_univ⟩
    obtain ⟨S, hS, huniv⟩ :=
      exists_subgraph_iso_pathGraph_cliqueMaxPathLength Fintype.card_pos hcl
    rw [coe_univ] at huniv
    exact (sub_one_le_cliqueMaxPathLength hcl).trans <|
      le_csSup (bddAbove_cliqueMaxPathLength_set _ T) ⟨S, hS, (Set.subset_univ _).trans huniv⟩
  · rw [Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)]; exact Nat.zero_le _

end PathSizeFunction

/-! ### 2. Connected Longest-Path Cycle and Endpoint Dichotomy -/

section LongestPathDichotomy

variable {V : Type*}

private lemma exists_longest_isPath_univ [Finite V] (G : SimpleGraph V) (hne : Nonempty V) :
    ∃ (u v : V) (p : G.Walk u v),
      p.IsPath ∧ ∀ ⦃a b : V⦄ (q : G.Walk a b), q.IsPath → q.length ≤ p.length := by
  classical
  let _ := Fintype.ofFinite V
  let P : ℕ → Prop := fun l ↦ ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = l
  have h0 : P 0 := ⟨hne.some, hne.some, .nil, .nil, rfl⟩
  have hle : ∀ l, P l → l ≤ Fintype.card V := by
    rintro l ⟨_, _, p, hp, rfl⟩
    have hcard : p.support.toFinset.card ≤ (univ : Finset V).card := card_le_card (subset_univ _)
    rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support, card_univ] at hcard
    omega
  obtain ⟨u, v, p, hp, hlen⟩ := Nat.findGreatest_spec (P := P) (m := 0) (Nat.zero_le _) h0
  exact ⟨u, v, p, hp, fun a b q hq ↦
    hlen ▸ Nat.le_findGreatest (hle q.length ⟨a, b, q, hq, rfl⟩) ⟨a, b, q, hq, rfl⟩⟩

private lemma mem_support_of_adj_start_longest {G : SimpleGraph V} {u v w : V} {p : G.Walk u v}
    (hp : p.IsPath) (hmax : ∀ ⦃a b : V⦄ (q : G.Walk a b), q.IsPath → q.length ≤ p.length)
    (hadj : G.Adj u w) : w ∈ p.support := by
  by_contra hw
  have hlen := hmax (Walk.cons hadj.symm p) (hp.cons hw)
  rw [Walk.length_cons] at hlen; omega

private lemma mem_support_of_adj_end_longest {G : SimpleGraph V} {u v w : V} {p : G.Walk u v}
    (hp : p.IsPath) (hmax : ∀ ⦃a b : V⦄ (q : G.Walk a b), q.IsPath → q.length ≤ p.length)
    (hadj : G.Adj v w) : w ∈ p.support := by
  simpa using mem_support_of_adj_start_longest hp.reverse
    (fun _ _ q hq ↦ by simpa using hmax q hq) hadj

private lemma pos_degree_of_connected_of_two_le_card [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) (v : V) :
    1 ≤ G.degree v := by
  classical
  have hcard : #(univ.erase v) = Fintype.card V - 1 := by
    rw [card_erase_of_mem (mem_univ v), card_univ]
  obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < #(univ.erase v))
  have hwv : w ≠ v := (mem_erase.mp hw).1
  obtain ⟨p⟩ := hconn.preconnected v w
  cases p with
  | nil => exact (hwv rfl).elim
  | @cons _ z _ hadj _ =>
    rw [← card_neighborFinset_eq_degree]
    exact card_pos.mpr ⟨z, (G.mem_neighborFinset v z).mpr hadj⟩

private lemma forall_mem_support_of_longest_isPath_cycle {G : SimpleGraph V}
    (hconn : G.Connected) {u v a : V} {p : G.Walk u v} {c : G.Walk a a}
    (hc : c.IsCycle) (hlen : c.length = p.length + 1) (hsupp : ∀ z, z ∈ c.support ↔ z ∈ p.support)
    (hmax : ∀ ⦃x y : V⦄ (q : G.Walk x y), q.IsPath → q.length ≤ p.length) :
    ∀ w : V, w ∈ p.support := by
  classical
  intro w
  by_contra hw
  have hwc : w ∉ c.support := fun h ↦ hw ((hsupp w).mp h)
  obtain ⟨W⟩ := hconn.preconnected w a
  obtain ⟨b, B, _, _, hbF, hBF, _⟩ :=
    Walk.exists_eq_append_of_exists_mem_support c.support.toFinset W
      ⟨a, W.end_mem_support, List.mem_toFinset.mpr c.start_mem_support⟩
  have hbc : b ∈ c.support := List.mem_toFinset.mp hbF
  have hBne : ¬B.Nil := fun hnil ↦ hwc (hnil.eq ▸ hbc)
  have hadj : G.Adj B.penultimate b := B.adj_penultimate hBne
  have hxc : B.penultimate ∉ c.support := fun h ↦
    hBF _ (List.mem_of_mem_dropLast (Walk.penultimate_mem_dropLast_support hBne))
      hadj.ne (List.mem_toFinset.mpr h)
  obtain ⟨_, q, hq, hqlen, hqsupp⟩ := hc.exists_isPath_from_mem_support hbc
  have hle := hmax (Walk.cons hadj q) (hq.cons fun h ↦ hxc ((hqsupp _).mp h))
  rw [Walk.length_cons, hqlen, hlen] at hle; omega

/-- If `G` is connected, `p` is a longest path in `G`, and `c` is a cycle in `G` containing every
vertex of `p.support`, then `c` has length `p.length + 1` and both `c` and `p` visit every vertex
of `G`. -/
theorem forall_mem_support_of_longest_isPath_of_isCycle {G : SimpleGraph V}
    (hconn : G.Connected) {u v a : V} {p : G.Walk u v} {c : G.Walk a a}
    (hp : p.IsPath) (hc : c.IsCycle) (hsub : ∀ z ∈ p.support, z ∈ c.support)
    (hmax : ∀ ⦃x y : V⦄ (q : G.Walk x y), q.IsPath → q.length ≤ p.length) :
    c.length = p.length + 1 ∧ (∀ w : V, w ∈ c.support) ∧ ∀ w : V, w ∈ p.support := by
  classical
  obtain ⟨_, q₀, hq₀, hq₀len, hq₀supp⟩ := hc.exists_isPath_from_mem_support c.start_mem_support
  have hc3 : 3 ≤ c.length := hc.three_le_length
  have hfin_eq : q₀.support.toFinset = c.support.toFinset := by ext z; simp [hq₀supp z]
  have hcard_c : #c.support.toFinset = c.length := by
    rw [← hfin_eq, List.toFinset_card_of_nodup hq₀.support_nodup, Walk.length_support, hq₀len]
    omega
  have hcard_p : #p.support.toFinset = p.length + 1 := by
    rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support]
  have hfinsub : p.support.toFinset ⊆ c.support.toFinset :=
    fun z hz ↦ List.mem_toFinset.mpr (hsub z (List.mem_toFinset.mp hz))
  have hle1 : p.length + 1 ≤ c.length := by have := card_le_card hfinsub; omega
  have hle2 : c.length - 1 ≤ p.length := hq₀len ▸ hmax q₀ hq₀
  have hclen : c.length = p.length + 1 := by omega
  have hfin_pc : p.support.toFinset = c.support.toFinset :=
    eq_of_subset_of_card_le hfinsub (by omega)
  have hiff : ∀ z, z ∈ c.support ↔ z ∈ p.support := fun z ↦ by
    have hz := Finset.ext_iff.mp hfin_pc.symm z
    rwa [List.mem_toFinset, List.mem_toFinset] at hz
  have hall_p : ∀ w : V, w ∈ p.support :=
    forall_mem_support_of_longest_isPath_cycle hconn hc hclen hiff hmax
  exact ⟨hclen, fun w ↦ (hiff w).mpr (hall_p w), hall_p⟩

/-- For any longest path `p` from `u` to `v` of length at least `2` in a finite graph `G`, either
there exists a cycle `c` of length `p.length + 1` with the same vertex support as `p`, or `u` and
`v` are nonadjacent and satisfy `G.degree u + G.degree v ≤ p.length`. -/
theorem exists_isCycle_or_degree_add_degree_le_of_longest_isPath [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} {p : G.Walk u v} (hp : p.IsPath) (hL : 2 ≤ p.length)
    (hmax : ∀ ⦃a b : V⦄ (q : G.Walk a b), q.IsPath → q.length ≤ p.length) :
    (∃ (a : V) (c : G.Walk a a), c.IsCycle ∧ c.length = p.length + 1 ∧
        ∀ z, z ∈ c.support ↔ z ∈ p.support) ∨
      (¬G.Adj u v ∧ G.degree u + G.degree v ≤ p.length) := by
  classical
  let A : Finset ℕ := (range p.length).filter fun i ↦ G.Adj u (p.getVert (i + 1))
  let B : Finset ℕ := (range p.length).filter fun i ↦ G.Adj v (p.getVert i)
  have hdegU : G.degree u = #A := by
    rw [← card_neighborFinset_eq_degree]
    refine (card_bij (fun i _ ↦ p.getVert (i + 1))
      (fun i hi ↦ (mem_neighborFinset G u _).mpr (mem_filter.mp hi).2)
      (fun i₁ hi₁ i₂ hi₂ heq ↦ by
        simp only [mem_filter, mem_range] at hi₁ hi₂
        have := hp.getVert_injOn (by simp; omega) (by simp; omega) heq; omega) ?_).symm
    intro w hw
    rw [mem_neighborFinset] at hw
    obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp
      (mem_support_of_adj_start_longest hp hmax hw)
    have hj0 : j ≠ 0 := fun h0 ↦ hw.ne (by simp [h0])
    exact ⟨j - 1, mem_filter.mpr ⟨mem_range.mpr (by omega), by rwa [show j - 1 + 1 = j by omega]⟩,
      by congr 1; omega⟩
  have hdegV : G.degree v = #B := by
    rw [← card_neighborFinset_eq_degree]
    refine (card_bij (fun i _ ↦ p.getVert i)
      (fun i hi ↦ (mem_neighborFinset G v _).mpr (mem_filter.mp hi).2)
      (fun i₁ hi₁ i₂ hi₂ heq ↦ by
        simp only [mem_filter, mem_range] at hi₁ hi₂
        exact hp.getVert_injOn (by simp; omega) (by simp; omega) heq) ?_).symm
    intro w hw
    rw [mem_neighborFinset] at hw
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp
      (mem_support_of_adj_end_longest hp hmax hw)
    have hiL : i ≠ p.length := fun h0 ↦ hw.ne (by simp [h0])
    exact ⟨i, mem_filter.mpr ⟨mem_range.mpr (by omega), hw⟩, rfl⟩
  by_cases hdisj : Disjoint A B
  · right
    refine ⟨fun hadj_uv ↦ ?_, ?_⟩
    · have h0A : 0 ∈ A := mem_filter.mpr ⟨mem_range.mpr (by omega), by
        simpa using p.adj_getVert_succ (i := 0) (by omega)⟩
      have h0B : 0 ∈ B := mem_filter.mpr ⟨mem_range.mpr (by omega), by simpa using hadj_uv.symm⟩
      exact disjoint_left.mp hdisj h0A h0B
    · rw [hdegU, hdegV, ← card_union_of_disjoint hdisj]
      exact (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans_eq
        (card_range p.length)
  · left
    obtain ⟨i, hiA, hiB⟩ := not_disjoint_iff.mp hdisj
    simp only [A, B, mem_filter, mem_range] at hiA hiB
    obtain ⟨hiL, hadjU⟩ := hiA
    obtain ⟨_, hadjV⟩ := hiB
    let P₁ : G.Walk u (p.getVert i) := p.take i
    let P₂ : G.Walk (p.getVert (i + 1)) v := p.drop (i + 1)
    have hP₁_len : P₁.length = i := by simp [P₁, Nat.min_eq_left hiL.le]
    have hP₁_mem : ∀ z, z ∈ P₁.support ↔ ∃ j ≤ i, p.getVert j = z := fun z ↦ by
      rw [Walk.mem_support_iff_exists_getVert]
      exact ⟨fun ⟨j, h, hj⟩ ↦
          ⟨j, hP₁_len ▸ hj, by rw [← h, Walk.take_getVert, min_eq_right (hP₁_len ▸ hj)]⟩,
        fun ⟨j, hji, h⟩ ↦ ⟨j, by rw [Walk.take_getVert, min_eq_right hji, h], hP₁_len.symm ▸ hji⟩⟩
    have hP₂_mem : ∀ z, z ∈ P₂.support ↔
        ∃ j, i + 1 ≤ j ∧ j ≤ p.length ∧ p.getVert j = z := fun z ↦ by
      rw [Walk.mem_support_iff_exists_getVert]
      exact ⟨fun ⟨j, h, hj⟩ ↦ ⟨i + 1 + j, by omega, by rw [Walk.drop_length] at hj; omega,
          by rw [← h, Walk.drop_getVert]⟩,
        fun ⟨j, hij, hjL, h⟩ ↦ ⟨j - (i + 1),
          by rw [Walk.drop_getVert, show i + 1 + (j - (i + 1)) = j by omega, h],
          by rw [Walk.drop_length]; omega⟩⟩
    have hdisjP : P₁.support.Disjoint P₂.support := fun z hz₁ hz₂ ↦ by
      obtain ⟨j₁, hj₁, rfl⟩ := (hP₁_mem z).mp hz₁
      obtain ⟨j₂, hj₂, hj₂L, heq⟩ := (hP₂_mem _).mp hz₂
      have := hp.getVert_injOn (by simp; omega) (by simp; omega) heq; omega
    have hne_edge : s(u, p.getVert (i + 1)) ≠ s(v, p.getVert i) := fun heq ↦ by
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨huv, _⟩ | ⟨hui, hvi⟩
      · have : (0 : ℕ) = p.length :=
          hp.getVert_injOn (by simp) (by simp) (by simpa using huv)
        omega
      · have h1 : (0 : ℕ) = i :=
          hp.getVert_injOn (by simp) (by simp; omega) (by simpa using hui)
        have h2 : i + 1 = p.length :=
          hp.getVert_injOn (by simp; omega) (by simp) (by simpa using hvi)
        omega
    let c : G.Walk u u := Walk.cons hadjU (P₂.append (Walk.cons hadjV P₁.reverse))
    refine ⟨u, c, (hp.take i).isCycle_cons_append_cons_reverse (hp.drop (i + 1)) hdisjP
        hadjU hadjV hne_edge, ?_, fun z ↦ ?_⟩
    · simp only [c, P₁, P₂, Walk.length_cons, Walk.length_append, Walk.length_reverse,
        Walk.take_length, Walk.drop_length, Nat.min_eq_left hiL.le]; omega
    · simp only [c, Walk.support_cons, List.mem_cons, Walk.mem_support_append_iff,
        Walk.support_reverse, List.mem_reverse]
      rw [hP₁_mem, hP₂_mem, Walk.mem_support_iff_exists_getVert]
      refine ⟨?_, fun ⟨j, hj, hjL⟩ ↦ if hji : j ≤ i then Or.inr (Or.inr (Or.inr ⟨j, hji, hj⟩))
        else Or.inr (Or.inl ⟨j, by omega, hjL, hj⟩)⟩
      rintro (rfl | ⟨j, _, hjL, rfl⟩ | rfl | ⟨j, hji, rfl⟩)
      · exact ⟨0, by simp, Nat.zero_le _⟩
      · exact ⟨j, rfl, hjL⟩
      · exact ⟨p.length, by simp, le_rfl⟩
      · exact ⟨j, rfl, by omega⟩

/-- **Longest-Path Cycle and Endpoint Dichotomy**: in any finite connected graph `G` on at least
two vertices, either:
1. `G` contains a spanning path of length `Fintype.card V - 1` visiting every vertex of `G` (and,
   whenever `3 ≤ Fintype.card V`, a Hamiltonian cycle of length `Fintype.card V`), or
2. there exists a longest path `p` in `G` whose starting endpoint `v` satisfies
   `1 ≤ G.degree v`, `2 * G.degree v ≤ p.length`, and has all its neighbors in `p.support`. -/
theorem exists_spanning_isPath_or_longest_isPath [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (∃ (u v : V) (p : G.Walk u v),
        p.IsPath ∧ p.length = Fintype.card V - 1 ∧ (∀ x : V, x ∈ p.support) ∧
          (3 ≤ Fintype.card V →
            ∃ (a : V) (c : G.Walk a a),
              c.IsCycle ∧ c.length = Fintype.card V ∧ ∀ x : V, x ∈ c.support)) ∨
      ∃ (v w : V) (p : G.Walk v w),
        p.IsPath ∧ (∀ ⦃a b : V⦄ (q : G.Walk a b), q.IsPath → q.length ≤ p.length) ∧
          1 ≤ G.degree v ∧ 2 * G.degree v ≤ p.length ∧ ∀ x : V, G.Adj v x → x ∈ p.support := by
  classical
  obtain ⟨u, v, p, hp, hmax⟩ := exists_longest_isPath_univ G hconn.nonempty
  by_cases hL2 : 2 ≤ p.length
  · rcases exists_isCycle_or_degree_add_degree_le_of_longest_isPath hp hL2 hmax with
      ⟨a, c, hc, hclen, hcsupp⟩ | ⟨_, hdegsum⟩
    · left
      have hall : ∀ x : V, x ∈ p.support :=
        forall_mem_support_of_longest_isPath_cycle hconn hc hclen hcsupp hmax
      have hcard : Fintype.card V = p.length + 1 := by
        have hfin : p.support.toFinset = univ := by ext x; simp [hall x]
        calc Fintype.card V = #(univ : Finset V) := card_univ.symm
          _ = #p.support.toFinset := by rw [hfin]
          _ = p.support.length := List.toFinset_card_of_nodup hp.support_nodup
          _ = p.length + 1 := Walk.length_support p
      exact ⟨u, v, p, hp, by omega, hall,
        fun _ ↦ ⟨a, c, hc, hclen.trans hcard.symm, fun x ↦ (hcsupp x).mpr (hall x)⟩⟩
    · right
      by_cases hduv : G.degree u ≤ G.degree v
      · exact ⟨u, v, p, hp, hmax, pos_degree_of_connected_of_two_le_card hconn hn u, by omega,
          fun x hx ↦ mem_support_of_adj_start_longest hp hmax hx⟩
      · refine ⟨v, u, p.reverse, hp.reverse, fun a b q hq ↦ by simpa using hmax q hq,
          pos_degree_of_connected_of_two_le_card hconn hn v,
          by rw [Walk.length_reverse]; omega, fun x hx ↦ ?_⟩
        rw [Walk.support_reverse, List.mem_reverse]
        exact mem_support_of_adj_end_longest hp hmax hx
  · left
    have hdu : 1 ≤ G.degree u := pos_degree_of_connected_of_two_le_card hconn hn u
    rw [← card_neighborFinset_eq_degree] at hdu
    obtain ⟨z, hz⟩ := card_pos.mp hdu
    have hadj : G.Adj u z := (G.mem_neighborFinset u z).mp hz
    have hL1 : p.length = 1 := by
      have h1 : 1 ≤ p.length := by
        simpa using hmax (Walk.cons hadj .nil) (Walk.IsPath.mk' (by simp [hadj.ne]))
      omega
    have hall : ∀ w : V, w ∈ p.support := by
      intro w
      by_contra hw
      obtain ⟨q, hq⟩ := (hconn.preconnected u w).exists_isPath
      have hqlen : q.length ≤ 1 := hL1 ▸ hmax q hq
      have hwu : w ≠ u := fun h ↦ hw (h ▸ p.start_mem_support)
      cases p with
      | nil => simp at hL1
      | cons hp₁ p' =>
        cases p' with
        | cons _ _ => simp at hL1
        | nil =>
          cases q with
          | nil => exact hwu rfl
          | cons hq₁ q' =>
            cases q' with
            | cons _ _ => simp at hqlen
            | nil =>
              have hne : w ≠ v := fun h ↦ hw (by simp [h])
              let r : G.Walk w v := .cons hq₁.symm (.cons hp₁ .nil)
              have hle := hmax r (Walk.IsPath.mk' (by simp [r, hq₁.ne.symm, hp₁.ne, hne]))
              simp [r, hL1] at hle
    have hcard : Fintype.card V = 2 := by
      have hfin : p.support.toFinset = univ := by ext x; simp [hall x]
      calc Fintype.card V = #(univ : Finset V) := card_univ.symm
        _ = #p.support.toFinset := by rw [hfin]
        _ = p.support.length := List.toFinset_card_of_nodup hp.support_nodup
        _ = 2 := by rw [Walk.length_support, hL1]
    exact ⟨u, v, p, hp, by omega, hall, fun h3 ↦ by omega⟩

/-- If `G` admits a spanning path `p` of length `Fintype.card V - 1` visiting every vertex, then
every finset `T` satisfies `cliqueMaxPathLength G T = Fintype.card V - 1`. -/
theorem cliqueMaxPathLength_eq_card_sub_one_of_spanning_isPath [Fintype V] {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) (hlen : p.length = Fintype.card V - 1)
    (hsupp : ∀ x : V, x ∈ p.support) (T : Finset V) :
    cliqueMaxPathLength G T = Fintype.card V - 1 :=
  le_antisymm (cliqueMaxPathLength_le_card_sub_one G T)
    (hlen ▸ le_cliqueMaxPathLength_of_isPath hp fun x _ ↦ hsupp x)

/-- If every path in `G` has length at most `r`, then `cliqueMaxPathLength G T ≤ r` for every
finset `T`. -/
theorem cliqueMaxPathLength_le_of_forall_isPath_length_le {G : SimpleGraph V} {r : ℕ}
    (hmax : ∀ ⦃a b : V⦄ (q : G.Walk a b), q.IsPath → q.length ≤ r) (T : Finset V) :
    cliqueMaxPathLength G T ≤ r := by
  rw [cliqueMaxPathLength_eq_sSup_isPath]
  by_cases hne : {k : ℕ | ∃ (u v : V) (p : G.Walk u v),
      p.IsPath ∧ p.length = k ∧ ∀ x ∈ T, x ∈ p.support}.Nonempty
  · exact csSup_le hne fun _ ⟨_, _, p, hp, hk, _⟩ ↦ hk ▸ hmax p hp
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]; exact Nat.zero_le r

/-- If `p` is a longest path in `G` from `v` to `w` and all neighbors of `v` lie in `p.support`,
then every clique `T` containing `v` satisfies `cliqueMaxPathLength G T = p.length`. -/
theorem cliqueMaxPathLength_eq_of_longest_isPath_of_mem [Finite V] {G : SimpleGraph V} {v w : V}
    {p : G.Walk v w} (hp : p.IsPath)
    (hmax : ∀ ⦃a b : V⦄ (q : G.Walk a b), q.IsPath → q.length ≤ p.length)
    (hnb : ∀ x : V, G.Adj v x → x ∈ p.support) {T : Finset V} (hcl : G.IsClique (T : Set V))
    (hv : v ∈ T) :
    cliqueMaxPathLength G T = p.length := by
  refine le_antisymm (cliqueMaxPathLength_le_of_forall_isPath_length_le hmax T) ?_
  refine le_cliqueMaxPathLength_of_isPath hp fun x hx ↦ ?_
  by_cases hxv : x = v
  · exact hxv ▸ p.start_mem_support
  · exact hnb x (hcl hv hx (Ne.symm hxv))

/-- The number of `t`-cliques of `G` containing a given vertex `v` is at most
`(G.degree v).choose (t - 1)`. -/
theorem card_filter_mem_cliqueFinset_le_choose_degree [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (t : ℕ) :
    #((G.cliqueFinset t).filter (v ∈ ·)) ≤ (G.degree v).choose (t - 1) := by
  rw [← card_neighborFinset_eq_degree, ← card_powersetCard (t - 1) (G.neighborFinset v)]
  refine card_le_card_of_injOn (fun T ↦ T.erase v) ?_ fun T₁ hT₁ T₂ hT₂ heq ↦ ?_
  · intro T hT
    simp only [mem_coe, mem_filter, mem_cliqueFinset_iff] at hT
    rw [mem_coe, mem_powersetCard]
    refine ⟨fun w hw ↦ ?_, by rw [card_erase_of_mem hT.2, hT.1.card_eq]⟩
    rw [mem_erase] at hw
    exact (G.mem_neighborFinset v w).mpr (hT.1.isClique hT.2 hw.2 hw.1.symm)
  · dsimp only at heq
    simp only [mem_coe, mem_filter] at hT₁ hT₂
    rw [← insert_erase hT₁.2, ← insert_erase hT₂.2, heq]

end LongestPathDichotomy

/-! ### 3. Concrete Witnesses -/

/-- Concrete witness on `K₄`: `K₄` has `4` triangles, and every triangle in `K₄` lies on a
Hamiltonian path of length `3`. -/
theorem cliqueMaxPathLength_top_fin_four_witness :
    (⊤ : SimpleGraph (Fin 4)).copyCount (⊤ : SimpleGraph (Fin 3)) = 4 ∧
      cliqueMaxPathLength (⊤ : SimpleGraph (Fin 4)) {0, 1, 2} = 3 := by
  refine ⟨?_, by simp⟩
  rw [copyCount_top_eq_card_cliqueFinset]
  have heq : (⊤ : SimpleGraph (Fin 4)).cliqueFinset 3 = univ.powersetCard 3 := by
    ext S; simp [mem_cliqueFinset_iff, (⊤ : SimpleGraph (Fin 4)).isNClique_iff]
  rw [heq, card_powersetCard, card_univ, Fintype.card_fin]
  decide

/-- Concrete witness on `P₄` (`pathGraph 4`): the edge `{0, 1}` is a `2`-clique whose maximum
containing path in `pathGraph 4` has length `3`. -/
theorem cliqueMaxPathLength_pathGraph_four_witness :
    (pathGraph 4).IsNClique 2 ({0, 1} : Finset (Fin 4)) ∧
      cliqueMaxPathLength (pathGraph 4) ({0, 1} : Finset (Fin 4)) = 3 := by
  refine ⟨by decide, le_antisymm ?_ ?_⟩
  · simpa using cliqueMaxPathLength_le_card_sub_one (pathGraph 4) ({0, 1} : Finset (Fin 4))
  · exact le_csSup (bddAbove_cliqueMaxPathLength_set _ _)
      ⟨⊤, ⟨Subgraph.topIso.symm⟩, Set.subset_univ _⟩

end Papers.arxiv_2301_05678
