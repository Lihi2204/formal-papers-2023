module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elod P. Csirmaz, Laszlo Csirmaz,
   "Synchronizing Many Filesystems in Near Linear Time", arXiv:2302.09666 (v1),
   https://arxiv.org/abs/2302.09666. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import PaperLib.Combinatorics.Digraph.RootedForest
public import PaperLib.Combinatorics.LabeledTree.RootedForest
public import Papers.arxiv_2302_09666.UpdateAndRefluence

/-!
# Rooted Forest Bridges, Conflict Resolution, and Mergers

Canonical rooted-forest graph/digraph bridges for `ForestNamespace`, conflict-free merger
theory, single-command canonical extension, and conflict-graph edge elimination from
`arXiv:2302.09666v1`, proved under standard Lean axioms.

## Main declarations

* `parentDigraph`, `isRootedForest_parentDigraph`, `forestNamespaceOfRootedForestDigraph`,
  `forestNamespaceOfFiniteRootedForestDigraph`, `isRootedForest_parentGraph`.
* `isConflictFree_of_isCanonicalSet`, `exists_maximal_isConflictFree_superset`,
  `isMerger_iff_maximal_isConflictFree`, `setApplicable_of_isMerger`,
  `isSome_execSet_of_isMerger`, `exists_isMerger_superset`, `exists_isMerger`.
* `exists_insert_isCanonicalSet_of_ssubset`, `exists_insert_isCanonicalSet_of_not_isMerger`.
* `conflictGraph`, `conflictGraph_adj`, `isIndepSet_conflictGraph_iff`,
  `isMerger_iff_maximal_isIndepSet_conflictGraph`, `conflictElimStep`, `ConflictElimStep`,
  `isMerger_of_conflictElim_terminal`, `exists_conflictElim_to_isMerger`.

## Source correspondence

* `\label{subsec:filesystem}` (Section 2.1, lines 533–542): `parentDigraph`,
  `isRootedForest_parentDigraph`, `forestNamespaceOfRootedForestDigraph`,
  `isRootedForest_parentGraph`.
* `\label{prop:conflict1}`,
  `\label{prop:extend}` (Section 5.2, lines 1819–1905; Section 3.3 `\label{subsec:mergerOK}`):
  `isConflictFree_of_isCanonicalSet`, `isMerger_iff_maximal_isConflictFree`,
  `setApplicable_of_isMerger`, `exists_isMerger_superset`.
* `\label{subsec:create-merger}` (Section 3.4, lines 1053–1061):
  `exists_insert_isCanonicalSet_of_ssubset`, `exists_insert_isCanonicalSet_of_not_isMerger`.
* `\label{subsec:merger-conflict}` (Section 3.6, lines 1153–1165):
  `conflictGraph`, `isMerger_iff_maximal_isIndepSet_conflictGraph`, `conflictElimStep`,
  `ConflictElimStep`, `isMerger_of_conflictElim_terminal`, `exists_conflictElim_to_isMerger`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2302_09666

/-! ### 1. Canonical Rooted-Forest Bridges -/

section ForestBridges

/-- Directed parent-to-child graph induced by a `ForestNamespace`: an arc `(u, v)` means `u` is
the parent of `v`, so roots are directed sources. -/
def parentDigraph (N : Type*) [ForestNamespace N] : Digraph N where
  Adj u v := ForestNamespace.parent v = some u

theorem parentDigraph_def (N : Type*) [ForestNamespace N] :
    parentDigraph N = ⟨fun u v ↦ ForestNamespace.parent v = some u⟩ := by
  unfold parentDigraph; rfl

@[simp]
theorem parentDigraph_adj {N : Type*} [ForestNamespace N] (u v : N) :
    (parentDigraph N).Adj u v ↔ ForestNamespace.parent v = some u := Iff.rfl

/-- A node is a directed source in `parentDigraph N` iff it is a root (`parent r = none`). -/
theorem isSource_parentDigraph_iff {N : Type*} [ForestNamespace N] {r : N} :
    (parentDigraph N).IsSource r ↔ ForestNamespace.parent r = none := by
  rw [Digraph.isSource_iff]
  constructor
  · intro h; cases hp : ForestNamespace.parent r with
    | none => rfl
    | some p => exact absurd hp (h p)
  · intro h u hu; simp only [parentDigraph_adj] at hu; rw [h] at hu; cases hu

/-- Reachability along `parentDigraph N` agrees with `IsAncestor`. -/
theorem reflTransGen_parentDigraph_iff {N : Type*} [ForestNamespace N] {u v : N} :
    Relation.ReflTransGen (parentDigraph N).Adj u v ↔ IsAncestor u v := by
  constructor
  · intro h; induction h with
    | refl => exact isAncestor_refl u
    | tail _ hbc ih =>
      exact isAncestor_trans ih
        (isAncestor_of_isProperAncestor (isProperAncestor_of_parent_eq_some hbc))
  · intro h; rcases isAncestor_iff.mp h with ⟨k, hk⟩; clear h; induction k generalizing v with
    | zero =>
      simp only [parentIter_zero, Option.some.injEq] at hk
      subst hk; exact .refl
    | succ k ih =>
      rw [parentIter_succ_apply] at hk
      cases hp : ForestNamespace.parent v with
      | none => simp [hp] at hk
      | some p =>
        rw [hp, Option.bind_some] at hk
        exact (ih hk).tail hp

/-- Strict reachability along `parentDigraph N` agrees with `IsProperAncestor`. -/
theorem transGen_parentDigraph_iff {N : Type*} [ForestNamespace N] {u v : N} :
    Relation.TransGen (parentDigraph N).Adj u v ↔ IsProperAncestor u v := by
  constructor
  · intro h; induction h with
    | single hbc => exact isProperAncestor_of_parent_eq_some hbc
    | tail _ hbc ih =>
      exact isProperAncestor_trans ih (isProperAncestor_of_parent_eq_some hbc)
  · intro h; rcases isProperAncestor_iff_exists_parent.mp h with ⟨p, hp, hup⟩
    rcases isAncestor_iff_isProperAncestor_or_eq.mp hup with hup | rfl
    · exact Relation.TransGen.tail'_iff.mpr
        ⟨p, reflTransGen_parentDigraph_iff.mpr (isAncestor_of_isProperAncestor hup), hp⟩
    · exact .single hp

private lemma parentIter_depth_spec {N : Type*} [ForestNamespace N] (n : N) :
    ∃ r, ForestNamespace.parent r = none ∧ parentIter (depth n) n = some r := by
  have hne := parentIter_ne_none_of_le_depth (n := n) le_rfl
  cases h : parentIter (depth n) n with
  | none => exact absurd h hne
  | some r =>
    refine ⟨r, ?_, rfl⟩
    have hnone := parentIter_depth_add_one_eq_none n
    rwa [parentIter_succ, h, Option.bind_some] at hnone

/-- Every node `n` in a `ForestNamespace` is reachable in `parentDigraph N` from a root source. -/
theorem exists_isSource_reflTransGen_parentDigraph {N : Type*} [ForestNamespace N] (n : N) :
    ∃ r, (parentDigraph N).IsSource r ∧ Relation.ReflTransGen (parentDigraph N).Adj r n := by
  obtain ⟨r, hr, hiter⟩ := parentIter_depth_spec n
  exact ⟨r, isSource_parentDigraph_iff.mpr hr,
    reflTransGen_parentDigraph_iff.mpr (isAncestor_iff.mpr ⟨depth n, hiter⟩)⟩

/-- The inclusive underlying simple graph of `parentDigraph N` coincides with `parentGraph N`. -/
theorem toSimpleGraphInclusive_parentDigraph (N : Type*) [ForestNamespace N] :
    (parentDigraph N).toSimpleGraphInclusive = parentGraph N := by
  ext u v
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, parentDigraph_adj,
    parentGraph_adj]
  refine ⟨fun h ↦ h.2.symm, fun h ↦ ⟨?_, h.symm⟩⟩
  rintro rfl
  rcases h with hp | hp <;> exact parent_ne_self u hp

/-- The directed parent graph of any `ForestNamespace` is a `Digraph.IsRootedForest`. -/
theorem isRootedForest_parentDigraph (N : Type*) [ForestNamespace N] :
    (parentDigraph N).IsRootedForest := by
  refine Digraph.isRootedForest_iff.mpr ⟨Digraph.isOrientedForest_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · intro u v huv hvu
    exact isProperAncestor_asymm (isProperAncestor_of_parent_eq_some huv)
      (isProperAncestor_of_parent_eq_some hvu)
  · rw [toSimpleGraphInclusive_parentDigraph]; exact isAcyclic_parentGraph
  · intro v u₁ hu₁ u₂ hu₂
    simp only [Digraph.mem_inNeighborSet_iff, parentDigraph_adj] at hu₁ hu₂
    exact Option.some.inj (hu₁.symm.trans hu₂)

/-- Construct a `ForestNamespace` from a rooted-forest digraph in which every vertex is reachable
from a directed source. -/
@[instance_reducible]
noncomputable def forestNamespaceOfRootedForestDigraph {V : Type*} (D : Digraph V)
    (hF : D.IsRootedForest)
    (hreach : ∀ v : V, ∃ r, D.IsSource r ∧ Relation.ReflTransGen D.Adj r v) :
    ForestNamespace V where
  parent v := by
    classical exact if h : ∃ u : V, D.Adj u v then some h.choose else none
  exists_parentIter_eq_none v := by
    classical
    let par : V → Option V := fun x ↦ if h : ∃ u : V, D.Adj u x then some h.choose else none
    have hpar_eq : ∀ u x : V, par x = some u ↔ D.Adj u x := by
      intro u x; dsimp [par]; split_ifs with hx
      · exact ⟨fun h ↦ Option.some.inj h ▸ hx.choose_spec,
          fun h ↦ congrArg some (hF.eq_of_adj_right hx.choose_spec h)⟩
      · exact ⟨False.elim, fun h ↦ absurd ⟨u, h⟩ hx⟩
    have hpar_none : ∀ x : V, D.IsSource x → par x = none := fun x hx ↦ by
      dsimp [par]; split_ifs with h
      · exact absurd h.choose_spec (hx.not_adj h.choose)
      · rfl
    obtain ⟨r, hr_src, hr_reach⟩ := hreach v
    have hpath : ∀ x : V, Relation.ReflTransGen D.Adj r x →
        ∃ k : ℕ, Nat.iterate (fun o ↦ o.bind par) k (some x) = some r := by
      intro x hrx
      induction hrx with
      | refl => exact ⟨0, rfl⟩
      | @tail b c _ hbc ih =>
        obtain ⟨k, hk⟩ := ih
        have hcb : par c = some b := (hpar_eq b c).mpr hbc
        refine ⟨k + 1, ?_⟩
        rw [Function.iterate_succ_apply, Option.bind_some, hcb, hk]
    obtain ⟨k, hk⟩ := hpath v hr_reach
    refine ⟨k + 1, ?_⟩
    rw [Function.iterate_succ_apply', hk, Option.bind_some]
    exact hpar_none r hr_src

/-- Under `forestNamespaceOfRootedForestDigraph`, `parentDigraph V` recovers `D`. -/
theorem parentDigraph_forestNamespaceOfRootedForestDigraph {V : Type*} (D : Digraph V)
    (hF : D.IsRootedForest)
    (hreach : ∀ v : V, ∃ r, D.IsSource r ∧ Relation.ReflTransGen D.Adj r v) :
    @parentDigraph V (forestNamespaceOfRootedForestDigraph D hF hreach) = D := by
  classical
  ext u v
  change (if h : ∃ u' : V, D.Adj u' v then some h.choose else none) = some u ↔ D.Adj u v
  split_ifs with hv
  · exact ⟨fun h ↦ Option.some.inj h ▸ hv.choose_spec,
      fun h ↦ congrArg some (hF.eq_of_adj_right hv.choose_spec h)⟩
  · exact ⟨False.elim, fun h ↦ absurd ⟨u, h⟩ hv⟩

private lemma exists_isSource_reflTransGen_of_finite_isAcyclic {V : Type*} [Finite V]
    {D : Digraph V} (hacyc : D.IsAcyclic) (v : V) :
    ∃ r, D.IsSource r ∧ Relation.ReflTransGen D.Adj r v := by
  have : IsTrans V (Relation.TransGen D.Adj) := ⟨fun _ _ _ ↦ Relation.TransGen.trans⟩
  have : Std.Irrefl (Relation.TransGen D.Adj) := ⟨hacyc⟩
  have hwf := Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen D.Adj)
  induction v using hwf.induction with
  | h x ih =>
    by_cases hx : D.IsSource x
    · exact ⟨x, hx, .refl⟩
    · rw [Digraph.isSource_iff] at hx; push Not at hx
      obtain ⟨u, hux⟩ := hx
      obtain ⟨r, hr_src, hr_reach⟩ := ih u (.single hux)
      exact ⟨r, hr_src, hr_reach.tail hux⟩

/-- Every finite rooted-forest digraph induces a `ForestNamespace`. -/
@[instance_reducible]
noncomputable def forestNamespaceOfFiniteRootedForestDigraph {V : Type*} [Finite V]
    (D : Digraph V) (hF : D.IsRootedForest) : ForestNamespace V :=
  forestNamespaceOfRootedForestDigraph D hF
    (exists_isSource_reflTransGen_of_finite_isAcyclic hF.isAcyclic)

@[simp]
theorem parentDigraph_forestNamespaceOfFiniteRootedForestDigraph {V : Type*} [Finite V]
    (D : Digraph V) (hF : D.IsRootedForest) :
    @parentDigraph V (forestNamespaceOfFiniteRootedForestDigraph D hF) = D :=
  parentDigraph_forestNamespaceOfRootedForestDigraph D hF _

private lemma walk_parentGraph_root_eq {N : Type*} [ForestNamespace N] {u v : N}
    (w : (parentGraph N).Walk u v) :
    parentIter (depth u) u = parentIter (depth v) v := by
  induction w with
  | nil => rfl
  | @cons x y z hxy _ ih =>
    have hstep : parentIter (depth x) x = parentIter (depth y) y := by
      rcases parentGraph_adj.mp hxy with hxy | hyx
      · rw [depth_of_parent_eq_some hxy, parentIter_succ_of_parent_eq_some hxy]
      · rw [depth_of_parent_eq_some hyx, parentIter_succ_of_parent_eq_some hyx]
    exact hstep.trans ih

private lemma reachable_parentGraph_of_reflTransGen {N : Type*} [ForestNamespace N] {u v : N}
    (h : Relation.ReflTransGen (parentDigraph N).Adj u v) : (parentGraph N).Reachable u v := by
  induction h with
  | refl => exact .refl u
  | @tail b c _ hbc ih =>
    exact ih.trans (SimpleGraph.Adj.reachable (parentGraph_adj.mpr (Or.inr hbc)))

/-- The undirected `parentGraph N` together with the root set `{r | parent r = none}` forms a
`SimpleGraph.IsRootedForest`. -/
theorem isRootedForest_parentGraph (N : Type*) [ForestNamespace N] :
    (parentGraph N).IsRootedForest {r : N | ForestNamespace.parent r = none} := by
  rw [SimpleGraph.isRootedForest_iff]
  refine ⟨isAcyclic_parentGraph, fun c ↦ ?_⟩
  obtain ⟨v, rfl⟩ := Quot.exists_rep c
  obtain ⟨r, hr_none, hr_iter⟩ := parentIter_depth_spec v
  have hreach_rv : (parentGraph N).Reachable r v :=
    reachable_parentGraph_of_reflTransGen
      (reflTransGen_parentDigraph_iff.mpr (isAncestor_iff.mpr ⟨depth v, hr_iter⟩))
  refine ⟨r, ⟨hr_none, SimpleGraph.ConnectedComponent.sound hreach_rv⟩, ?_⟩
  rintro r' ⟨hr'_none, hr'_comp⟩
  obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact hr'_comp
  have heq := walk_parentGraph_root_eq w
  rw [depth_eq_zero_of_parent_eq_none hr'_none, parentIter_zero, hr_iter] at heq
  exact Option.some.inj heq

end ForestBridges

/-! ### 2. Conflict-Free Subsets, Maximal Conflict-Free Sets, and Mergers -/

section ConflictAndMergers

variable {N C : Type*} [ForestNamespace N]

/-- Every canonical command set is conflict-free. -/
theorem isConflictFree_of_isCanonicalSet {A : Finset (Cmd N C)} (hA : IsCanonicalSet A) :
    IsConflictFree A := by
  rw [isConflictFree_iff]
  intro σ τ hσ hτ hconf
  have hcanon := isCanonicalSet_iff.mp hA
  have hnot_dir_empty_pair : ∀ {a b : Cmd N C}, a ∈ A → b ∈ A →
      IsProperAncestor a.node b.node → ¬ (a.output ≠ .dir ∧ b.output ≠ .empty) := by
    intro a b ha hb hanc ⟨ha_ndir, hb_nemp⟩
    have hcomp : Comparable a.node b.node :=
      comparable_iff.mpr (Or.inl (isAncestor_of_isProperAncestor hanc))
    have hne : a.node ≠ b.node := (isProperAncestor_iff_isAncestor_and_ne.mp hanc).2
    rcases execChain_iff.mp (isExecConnected_iff.mp hcanon.2.2 ha hb hne hcomp) with hp | hp
    · rcases (execPath_cases hp).2.2 with ⟨_, _, hao, _, _⟩ | ⟨_, _, _, _, hrev⟩
      · exact ha_ndir hao
      · exact isProperAncestor_asymm hanc hrev
    · rcases (execPath_cases hp).2.2 with ⟨_, _, _, _, hrev⟩ | ⟨_, _, hbo, _, _⟩
      · exact isProperAncestor_asymm hanc hrev
      · exact hb_nemp hbo
  rcases inConflict_iff.mp hconf with ⟨hne, hnode⟩ | ⟨hanc, ha, hb⟩ | ⟨hanc, hb, ha⟩
  · exact hne (hcanon.2.1 hσ hτ hnode)
  · exact hnot_dir_empty_pair hσ hτ hanc ⟨ha, hb⟩
  · exact hnot_dir_empty_pair hτ hσ hanc ⟨hb, ha⟩

/-- Any conflict-free subset `C₀ ⊆ U` extends to an inclusion-maximal conflict-free subset
`M ⊆ U`. -/
theorem exists_maximal_isConflictFree_superset
    (U C₀ : Finset (Cmd N C)) (hsub : C₀ ⊆ U) (hcf : IsConflictFree C₀) :
    ∃ M : Finset (Cmd N C), C₀ ⊆ M ∧ M ⊆ U ∧ IsConflictFree M ∧
      ∀ M' : Finset (Cmd N C), M' ⊆ U → IsConflictFree M' → M ⊆ M' → M' = M := by
  classical
  let S : Finset (Finset (Cmd N C)) :=
    U.powerset.filter (fun M ↦ C₀ ⊆ M ∧ IsConflictFree M)
  have hC₀ : C₀ ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, Finset.Subset.rfl, hcf⟩
  obtain ⟨M, hMS, hmax⟩ := S.exists_max_image Finset.card ⟨C₀, hC₀⟩
  rcases Finset.mem_filter.mp hMS with ⟨hMU, hC₀M, hMcf⟩
  refine ⟨M, hC₀M, Finset.mem_powerset.mp hMU, hMcf, fun M' hM'U hM'cf hMM' ↦ ?_⟩
  have hM'S : M' ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hM'U, hC₀M.trans hMM', hM'cf⟩
  exact (Finset.eq_of_subset_of_card_le hMM' (hmax M' hM'S)).symm

private lemma insert_isConflictFree_of_notMem_node [DecidableEq N] [DecidableEq C]
    {M : Finset (Cmd N C)} {τ' : Cmd N C}
    (hMcf : IsConflictFree M) (hnot : ∀ μ ∈ M, μ.node ≠ τ'.node)
    (hup : ∀ μ ∈ M, IsProperAncestor μ.node τ'.node → μ.output = .dir ∨ τ'.output = .empty)
    (hdown : ∀ μ ∈ M, IsProperAncestor τ'.node μ.node → τ'.output = .dir ∨ μ.output = .empty) :
    IsConflictFree (insert τ' M) := by
  rw [isConflictFree_iff] at hMcf ⊢
  intro a b ha hb hconf
  rcases Finset.mem_insert.mp ha with rfl | haM <;> rcases Finset.mem_insert.mp hb with rfl | hbM
  · exact inConflict_irrefl _ hconf
  · rcases inConflict_iff.mp hconf with ⟨_, hnode⟩ | ⟨hanc, hao, hbo⟩ | ⟨hanc, hbo, hao⟩
    · exact hnot b hbM hnode.symm
    · exact (hdown b hbM hanc).elim hao hbo
    · exact (hup b hbM hanc).elim hbo hao
  · rcases inConflict_iff.mp hconf with ⟨_, hnode⟩ | ⟨hanc, hao, hbo⟩ | ⟨hanc, hbo, hao⟩
    · exact hnot a haM hnode
    · exact (hup a haM hanc).elim hao hbo
    · exact (hdown a haM hanc).elim hbo hao
  · exact hMcf haM hbM hconf

private lemma isCanonicalSet_of_maximal_isConflictFree {ι : Type*} [DecidableEq N] [DecidableEq C]
    [Fintype ι] {A : ι → Finset (Cmd N C)} (hjr : AreJointlyRefluent A)
    {M : Finset (Cmd N C)} (hMU : M ⊆ Finset.univ.biUnion A) (hMcf : IsConflictFree M)
    (hMmax : ∀ M' : Finset (Cmd N C), M' ⊆ Finset.univ.biUnion A → IsConflictFree M' →
      M ⊆ M' → M' = M) : IsCanonicalSet M := by
  classical
  have hcan : ∀ i, IsCanonicalSet (A i) := (areJointlyRefluent_iff.mp hjr).1
  obtain ⟨Φ, hΦ⟩ := (areJointlyRefluent_iff.mp hjr).2
  have hΦ_node : ∀ {i : ι} {ξ : Cmd N C}, ξ ∈ A i → Φ ξ.node = ξ.input := fun {i ξ} hξ ↦
    (claim1Cond_iff.mp ((setApplicable_iff_claim1Cond (hcan i)).mp (hΦ i)) ξ hξ).1
  have hnot_conf_of_mem : ∀ {σ τ : Cmd N C}, σ ∈ M → τ ∈ M →
      IsProperAncestor σ.node τ.node → σ.output = .dir ∨ τ.output = .empty := by
    intro σ τ hσ hτ hanc
    by_contra hboth; push Not at hboth
    exact (isConflictFree_iff.mp hMcf) hσ hτ (inConflict_iff.mpr (Or.inr (Or.inl ⟨hanc, hboth⟩)))
  refine isCanonicalSet_iff_parent_connected.mpr ⟨?_, ?_, ?_, ?_⟩
  · intro σ hσ
    obtain ⟨i, _, hσi⟩ := Finset.mem_biUnion.mp (hMU hσ)
    exact (isCanonicalSet_iff.mp (hcan i)).1 σ hσi
  · intro σ τ hσ hτ hnode
    by_contra hne
    exact (isConflictFree_iff.mp hMcf) hσ hτ (inConflict_iff.mpr (Or.inl ⟨hne, hnode⟩))
  · intro σ τ p hσ hτ hanc hp
    by_contra hno; push Not at hno
    rcases isAncestor_iff_isProperAncestor_or_eq.mp
        (isAncestor_parent_of_isProperAncestor hanc hp) with hσp | rfl
    · obtain ⟨i, _, hσi⟩ := Finset.mem_biUnion.mp (hMU hσ)
      obtain ⟨j, _, hτj⟩ := Finset.mem_biUnion.mp (hMU hτ)
      have hΦσ : Φ σ.node = σ.input := hΦ_node hσi
      have hΦτ : Φ τ.node = τ.input := hΦ_node hτj
      rcases hnot_conf_of_mem hσ hτ hanc with hσdir | hτemp
      · have hσnull : ¬ σ.IsNull := (isCanonicalSet_iff.mp (hcan i)).1 σ hσi
        have hσndir : σ.input ≠ .dir :=
          fun h ↦ hσnull ((Cmd.isNull_iff σ).mpr (h.trans hσdir.symm))
        have hΦp : Φ p = .empty := Φ.descendant_eq_empty_of_ne_dir hσp (hΦσ ▸ hσndir)
        have hΦτe : Φ τ.node = .empty := Φ.descendant_eq_empty_of_ne_dir hanc (hΦσ ▸ hσndir)
        have hτnull : ¬ τ.IsNull := (isCanonicalSet_iff.mp (hcan j)).1 τ hτj
        have hτin : τ.input = .empty := hΦτ.symm.trans hΦτe
        have hτc : τ.IsConstructor := (Cmd.isConstructor_iff τ).mpr <| by
          rw [hτin, NodeVal.tp_empty, NodeVal.empty_lt_tp_iff]
          intro h; exact hτnull ((Cmd.isNull_iff τ).mpr (hτin.trans h.symm))
        have hp_in_Aj : ∃ τ' ∈ A j, τ'.node = p := by
          by_contra hnoAj; push Not at hnoAj
          have hdir := (claim1Cond_iff.mp ((setApplicable_iff_claim1Cond (hcan j)).mp (hΦ j))
            τ hτj).2.2 hτc p (isProperAncestor_of_parent_eq_some hp) hnoAj
          rw [hΦp] at hdir; cases hdir
        obtain ⟨τ', hτ'j, hτ'p⟩ := hp_in_Aj
        have hτ'dir : τ'.output = .dir := by
          rcases isConstructorPair_or_isDestructorPair_of_parent_of_isCanonicalSet
              (hcan j) hτ'j hτj (hτ'p ▸ hp) with hcp | hdp
          · exact (isConstructorPair_iff.mp hcp).2.2.1
          · exact absurd ⟨hτc, (isDestructor_and_isDestructor_of_isDestructorPair hdp).1⟩
              (Cmd.not_isConstructor_and_isDestructor τ)
        have hτ'U : τ' ∈ Finset.univ.biUnion A :=
          Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hτ'j⟩
        have hcf' : IsConflictFree (insert τ' M) := by
          refine insert_isConflictFree_of_notMem_node hMcf (fun μ hμ ↦ hτ'p ▸ hno μ hμ)
            (fun μ hμ hμp ↦ ?_) (fun μ _ _ ↦ Or.inl hτ'dir)
          by_cases hμo : μ.output = .dir
          · exact Or.inl hμo
          · exfalso
            have hμτ : IsProperAncestor μ.node τ.node :=
              isProperAncestor_trans (hτ'p ▸ hμp) (isProperAncestor_of_parent_eq_some hp)
            have hτne : τ.output ≠ .empty :=
              fun h ↦ hτnull ((Cmd.isNull_iff τ).mpr (hτin.trans h.symm))
            exact (isConflictFree_iff.mp hMcf) hμ hτ
              (inConflict_iff.mpr (Or.inr (Or.inl ⟨hμτ, hμo, hτne⟩)))
        have heq := hMmax (insert τ' M) (Finset.insert_subset hτ'U hMU) hcf'
          (Finset.subset_insert _ _)
        have hτ'M : τ' ∈ M := heq ▸ Finset.mem_insert_self τ' M
        exact hno τ' hτ'M hτ'p
      · have hτnull : ¬ τ.IsNull := (isCanonicalSet_iff.mp (hcan j)).1 τ hτj
        have hτnemp : τ.input ≠ .empty :=
          fun h ↦ hτnull ((Cmd.isNull_iff τ).mpr (h.trans hτemp.symm))
        have hΦp : Φ p = .dir :=
          Φ.ancestor_eq_dir_of_ne_empty (isProperAncestor_of_parent_eq_some hp) (hΦτ ▸ hτnemp)
        have hΦσd : Φ σ.node = .dir := Φ.ancestor_eq_dir_of_ne_empty hanc (hΦτ ▸ hτnemp)
        have hσnull : ¬ σ.IsNull := (isCanonicalSet_iff.mp (hcan i)).1 σ hσi
        have hσin : σ.input = .dir := hΦσ.symm.trans hΦσd
        have hσd : σ.IsDestructor := (Cmd.isDestructor_iff σ).mpr <| by
          rw [hσin, NodeVal.tp_dir, NodeVal.tp_lt_dir_iff]
          intro h; exact hσnull ((Cmd.isNull_iff σ).mpr (hσin.trans h.symm))
        have hp_in_Ai : ∃ τ' ∈ A i, τ'.node = p := by
          by_contra hnoAi; push Not at hnoAi
          have hemp := (claim1Cond_iff.mp ((setApplicable_iff_claim1Cond (hcan i)).mp (hΦ i))
            σ hσi).2.1 hσd p hσp hnoAi
          rw [hΦp] at hemp; cases hemp
        obtain ⟨τ', hτ'i, hτ'p⟩ := hp_in_Ai
        have hτ'emp : τ'.output = .empty := by
          have hcmp : Comparable σ.node τ'.node :=
            comparable_iff.mpr (Or.inl (isAncestor_of_isProperAncestor (hτ'p ▸ hσp)))
          have hne : σ.node ≠ τ'.node :=
            (isProperAncestor_iff_isAncestor_and_ne.mp (hτ'p ▸ hσp)).2
          rcases execChain_iff.mp
              (isExecConnected_iff.mp (isCanonicalSet_iff.mp (hcan i)).2.2 hσi hτ'i hne hcmp)
              with hpath | hpath
          · rcases (execPath_cases hpath).2.2 with ⟨hσc, _⟩ | ⟨_, _, _, _, hrev⟩
            · exact absurd ⟨hσc, hσd⟩ (Cmd.not_isConstructor_and_isDestructor σ)
            · exact absurd (hτ'p ▸ hσp) (isProperAncestor_asymm hrev)
          · rcases (execPath_cases hpath).2.2 with ⟨_, _, _, _, hrev⟩ | ⟨_, _, hτ'o, _, _⟩
            · exact absurd (hτ'p ▸ hσp) (isProperAncestor_asymm hrev)
            · exact hτ'o
        have hτ'U : τ' ∈ Finset.univ.biUnion A :=
          Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hτ'i⟩
        have hcf' : IsConflictFree (insert τ' M) := by
          refine insert_isConflictFree_of_notMem_node hMcf (fun μ hμ ↦ hτ'p ▸ hno μ hμ)
            (fun μ _ _ ↦ Or.inr hτ'emp) (fun μ hμ hpμ ↦ ?_)
          by_cases hμo : μ.output = .empty
          · exact Or.inr hμo
          · exfalso
            have hσμ : IsProperAncestor σ.node μ.node :=
              isProperAncestor_trans hσp (hτ'p ▸ hpμ)
            have hσndir : σ.output ≠ .dir :=
              fun h ↦ hσnull ((Cmd.isNull_iff σ).mpr (hσin.trans h.symm))
            exact (isConflictFree_iff.mp hMcf) hσ hμ
              (inConflict_iff.mpr (Or.inr (Or.inl ⟨hσμ, hσndir, hμo⟩)))
        have heq := hMmax (insert τ' M) (Finset.insert_subset hτ'U hMU) hcf'
          (Finset.subset_insert _ _)
        have hτ'M : τ' ∈ M := heq ▸ Finset.mem_insert_self τ' M
        exact hno τ' hτ'M hτ'p
    · exact hno σ hσ rfl
  · intro σ τ hσ hτ hp
    obtain ⟨i, _, hσi⟩ := Finset.mem_biUnion.mp (hMU hσ)
    obtain ⟨j, _, hτj⟩ := Finset.mem_biUnion.mp (hMU hτ)
    have hΦσ : Φ σ.node = σ.input := hΦ_node hσi
    have hΦτ : Φ τ.node = τ.input := hΦ_node hτj
    have hanc : IsProperAncestor σ.node τ.node := isProperAncestor_of_parent_eq_some hp
    have hσnull : ¬ σ.IsNull := (isCanonicalSet_iff.mp (hcan i)).1 σ hσi
    have hτnull : ¬ τ.IsNull := (isCanonicalSet_iff.mp (hcan j)).1 τ hτj
    rcases hnot_conf_of_mem hσ hτ hanc with hσdir | hτemp
    · have hσndir : σ.input ≠ .dir :=
        fun h ↦ hσnull ((Cmd.isNull_iff σ).mpr (h.trans hσdir.symm))
      have hτin : τ.input = .empty :=
        hΦτ.symm.trans (Φ.descendant_eq_empty_of_ne_dir hanc (hΦσ ▸ hσndir))
      have hτne : τ.output ≠ .empty :=
        fun h ↦ hτnull ((Cmd.isNull_iff τ).mpr (hτin.trans h.symm))
      exact Or.inl (execOrder_iff.mpr (Or.inr
        (isConstructorPair_iff.mpr ⟨hp, hσndir, hσdir, hτin, hτne⟩)))
    · have hτnemp : τ.input ≠ .empty :=
        fun h ↦ hτnull ((Cmd.isNull_iff τ).mpr (h.trans hτemp.symm))
      have hσin : σ.input = .dir :=
        hΦσ.symm.trans (Φ.ancestor_eq_dir_of_ne_empty hanc (hΦτ ▸ hτnemp))
      have hσndir : σ.output ≠ .dir :=
        fun h ↦ hσnull ((Cmd.isNull_iff σ).mpr (hσin.trans h.symm))
      exact Or.inr (execOrder_iff.mpr (Or.inl
        (isDestructorPair_iff.mpr ⟨hp, hτnemp, hτemp, hσin, hσndir⟩)))

/-- A subset `M ⊆ ⋃ᵢ Aᵢ` of a jointly refluent family is a merger iff it is maximal conflict-free
in `⋃ᵢ Aᵢ`. -/
theorem isMerger_iff_maximal_isConflictFree {ι : Type*} [DecidableEq N] [DecidableEq C]
    [Fintype ι] {A : ι → Finset (Cmd N C)} (hjr : AreJointlyRefluent A)
    {M : Finset (Cmd N C)} (hMU : M ⊆ Finset.univ.biUnion A) :
    IsMerger A M ↔ IsConflictFree M ∧
      ∀ M' : Finset (Cmd N C), M' ⊆ Finset.univ.biUnion A → IsConflictFree M' →
        M ⊆ M' → M' = M := by
  constructor
  · intro hM
    rcases isMerger_iff.mp hM with ⟨_, _, hMmax⟩
    refine ⟨isConflictFree_of_isCanonicalSet (isMerger_iff.mp hM).2.1,
      fun M' hM'U hM'cf hMM' ↦ ?_⟩
    obtain ⟨M'', hM'M'', hM''U, hM''cf, hM''max⟩ :=
      exists_maximal_isConflictFree_superset (Finset.univ.biUnion A) M' hM'U hM'cf
    have hM''can : IsCanonicalSet M'' :=
      isCanonicalSet_of_maximal_isConflictFree hjr hM''U hM''cf hM''max
    have hM''eqM : M'' = M := hMmax M'' hM''U hM''can (hMM'.trans hM'M'')
    exact Finset.Subset.antisymm (hM''eqM ▸ hM'M'') hMM'
  · rintro ⟨hMcf, hMmax⟩
    refine isMerger_iff.mpr
      ⟨hMU, isCanonicalSet_of_maximal_isConflictFree hjr hMU hMcf hMmax,
        fun M' hM'U hM'can hMM' ↦ hMmax M' hM'U (isConflictFree_of_isCanonicalSet hM'can) hMM'⟩

private lemma exists_mem_inConflict_of_not_mem_maximal {U M : Finset (Cmd N C)} {τ' : Cmd N C}
    (hMU : M ⊆ U) (hMcf : IsConflictFree M)
    (hMmax : ∀ M' : Finset (Cmd N C), M' ⊆ U → IsConflictFree M' → M ⊆ M' → M' = M)
    (hτ'U : τ' ∈ U) (hτ'nM : τ' ∉ M) :
    ∃ τ ∈ M, InConflict τ τ' := by
  classical
  have hnot_cf : ¬ IsConflictFree (insert τ' M) := fun hcf' ↦
    hτ'nM (hMmax (insert τ' M) (Finset.insert_subset hτ'U hMU) hcf'
      (Finset.subset_insert _ _) ▸ Finset.mem_insert_self τ' M)
  rw [isConflictFree_iff] at hnot_cf; push Not at hnot_cf
  obtain ⟨a, b, ha, hb, hconf⟩ := hnot_cf
  rcases Finset.mem_insert.mp ha with rfl | haM <;>
    rcases Finset.mem_insert.mp hb with rfl | hbM
  · exact absurd hconf (inConflict_irrefl _)
  · exact ⟨b, hbM, inConflict_symm.mp hconf⟩
  · exact ⟨a, haM, hconf⟩
  · exact absurd hconf ((isConflictFree_iff.mp hMcf) haM hbM)

private lemma exists_finset_support_of_isMerger {ι : Type*}
    {A : ι → Finset (Cmd N C)} {M : Finset (Cmd N C)} (hM : IsMerger A M) (i : ι) :
    ∃ s : Finset ι, i ∈ s ∧ (∀ μ ∈ M, ∃ k ∈ s, μ ∈ A k) := by
  classical
  have h : ∀ μ : M, ∃ k : ι, μ.1 ∈ A k := fun μ ↦ (isMerger_def.mp hM).1 μ.1 μ.2
  refine ⟨insert i (M.attach.image fun μ ↦ (h μ).choose), Finset.mem_insert_self _ _,
    fun μ hμ ↦ ⟨(h ⟨μ, hμ⟩).choose, Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨⟨μ, hμ⟩, Finset.mem_attach _ _, rfl⟩), (h ⟨μ, hμ⟩).choose_spec⟩⟩

private lemma not_isProperAncestor_and_notMem_of_isCanonicalSet_setApplicable {ι : Type*}
    {A : ι → Finset (Cmd N C)} {M : Finset (Cmd N C)}
    {Φ : Filesystem N C} (hcan : ∀ i, IsCanonicalSet (A i)) (hM : IsMerger A M)
    (happ : ∀ i, SetApplicable (A i) Φ) :
    ∀ {σ τ' : Cmd N C} {i : ι}, σ ∈ M → σ ∈ A i → τ' ∈ A i →
      (σ.IsDestructor → IsProperAncestor σ.node τ'.node →
        (∀ μ ∈ M, μ.node ≠ τ'.node) → False) ∧
      (σ.IsConstructor → IsProperAncestor τ'.node σ.node →
        (∀ μ ∈ M, μ.node ≠ τ'.node) → False) := by
  classical
  intro σ τ' i hσM hσi hτ'i
  obtain ⟨s, his, hMs⟩ := exists_finset_support_of_isMerger hM i
  let A' : s → Finset (Cmd N C) := fun k ↦ A k.1
  have hjr' : AreJointlyRefluent A' :=
    areJointlyRefluent_iff.mpr ⟨fun k ↦ hcan k.1, Φ, fun k ↦ happ k.1⟩
  have hMU' : M ⊆ Finset.univ.biUnion A' := fun μ hμ ↦
    let ⟨k, hks, hμk⟩ := hMs μ hμ
    Finset.mem_biUnion.mpr ⟨⟨k, hks⟩, Finset.mem_univ _, hμk⟩
  have hM' : IsMerger A' M := isMerger_def.mpr
    ⟨fun μ hμ ↦ let ⟨k, hks, hμk⟩ := hMs μ hμ; ⟨⟨k, hks⟩, hμk⟩, (isMerger_def.mp hM).2.1,
      fun M' hM' hM'can hMM' ↦ (isMerger_def.mp hM).2.2 M'
        (fun μ hμ ↦ let ⟨k, hk⟩ := hM' μ hμ; ⟨k.1, hk⟩) hM'can hMM'⟩
  obtain ⟨hMcf, hMmax⟩ := (isMerger_iff_maximal_isConflictFree hjr' hMU').mp hM'
  have hMcan : IsCanonicalSet M := (isMerger_def.mp hM).2.1
  constructor
  · intro hσd hστ' hnoM
    have hτ'nM : τ' ∉ M := fun h ↦ hnoM τ' h rfl
    have hτ'U : τ' ∈ Finset.univ.biUnion A' :=
      Finset.mem_biUnion.mpr ⟨⟨i, his⟩, Finset.mem_univ _, hτ'i⟩
    obtain ⟨τ, hτM, hconf⟩ := exists_mem_inConflict_of_not_mem_maximal hMU' hMcf hMmax hτ'U hτ'nM
    have hσ_ndir : σ.output ≠ .dir := fun h ↦
      ne_of_lt (lt_of_lt_of_le ((Cmd.isDestructor_iff σ).mp hσd) (ValType.le_dir _))
        (congrArg NodeVal.tp h)
    have hτ'o : τ'.output = .empty := by
      by_contra hne
      exact (isConflictFree_iff.mp (isConflictFree_of_isCanonicalSet (hcan i))) hσi hτ'i
        (inConflict_iff.mpr (Or.inr (Or.inl ⟨hστ', hσ_ndir, hne⟩)))
    rcases inConflict_iff.mp hconf with ⟨_, hnode⟩ | ⟨_, _, hne⟩ | ⟨hτ'τ, _, _⟩
    · exact hnoM τ hτM hnode
    · exact hne hτ'o
    · obtain ⟨μ, hμM, hμn⟩ := exists_node_of_isCanonicalSet_between hMcan hσM hτM hστ' hτ'τ
      exact hnoM μ hμM hμn
  · intro hσc hτ'σ hnoM
    have hτ'nM : τ' ∉ M := fun h ↦ hnoM τ' h rfl
    have hτ'U : τ' ∈ Finset.univ.biUnion A' :=
      Finset.mem_biUnion.mpr ⟨⟨i, his⟩, Finset.mem_univ _, hτ'i⟩
    obtain ⟨τ, hτM, hconf⟩ := exists_mem_inConflict_of_not_mem_maximal hMU' hMcf hMmax hτ'U hτ'nM
    have hσ_nemp : σ.output ≠ .empty := fun h ↦
      ne_of_gt (lt_of_le_of_lt (ValType.empty_le _) ((Cmd.isConstructor_iff σ).mp hσc))
        (congrArg NodeVal.tp h)
    have hτ'd : τ'.output = .dir := by
      by_contra hne
      exact (isConflictFree_iff.mp (isConflictFree_of_isCanonicalSet (hcan i))) hτ'i hσi
        (inConflict_iff.mpr (Or.inr (Or.inl ⟨hτ'σ, hne, hσ_nemp⟩)))
    rcases inConflict_iff.mp hconf with ⟨_, hnode⟩ | ⟨hττ', _, _⟩ | ⟨_, hne, _⟩
    · exact hnoM τ hτM hnode
    · obtain ⟨μ, hμM, hμn⟩ := exists_node_of_isCanonicalSet_between hMcan hτM hσM hττ' hτ'σ
      exact hnoM μ hμM hμn
    · exact hne hτ'd

/-- Any merger `M` of canonical command sets `Aᵢ` applicable to `Φ` is itself applicable to `Φ`. -/
theorem setApplicable_of_isMerger {ι : Type*}
    {A : ι → Finset (Cmd N C)} {M : Finset (Cmd N C)} {Φ : Filesystem N C}
    (hcan : ∀ i, IsCanonicalSet (A i)) (hM : IsMerger A M)
    (happ : ∀ i, SetApplicable (A i) Φ) : SetApplicable M Φ := by
  classical
  rcases isMerger_def.mp hM with ⟨hM1, hMcan, _⟩
  refine (setApplicable_iff_claim1Cond hMcan).mpr (claim1Cond_iff.mpr fun σ hσM ↦ ?_)
  obtain ⟨i, hσi⟩ := hM1 σ hσM
  rcases claim1Cond_iff.mp ((setApplicable_iff_claim1Cond (hcan i)).mp (happ i)) σ hσi
    with ⟨hin, hdest, hcons⟩
  refine ⟨hin, fun hσd n' hστ' hnoM ↦ ?_, fun hσc n' hn'σ hnoM ↦ ?_⟩
  · by_cases hAi : ∃ τ' ∈ A i, τ'.node = n'
    · obtain ⟨τ', hτ'i, rfl⟩ := hAi
      exact absurd hnoM ((not_isProperAncestor_and_notMem_of_isCanonicalSet_setApplicable
        hcan hM happ hσM hσi hτ'i).1 hσd hστ')
    · push Not at hAi; exact hdest hσd n' hστ' hAi
  · by_cases hAi : ∃ τ' ∈ A i, τ'.node = n'
    · obtain ⟨τ', hτ'i, rfl⟩ := hAi
      exact absurd hnoM ((not_isProperAncestor_and_notMem_of_isCanonicalSet_setApplicable
        hcan hM happ hσM hσi hτ'i).2 hσc hn'σ)
    · push Not at hAi; exact hcons hσc n' hn'σ hAi

/-- Executing any merger `M` on the common filesystem `Φ` always succeeds (`isSome = true`). -/
theorem isSome_execSet_of_isMerger {ι : Type*} [DecidableEq N] [DecidableEq C]
    {A : ι → Finset (Cmd N C)} {M : Finset (Cmd N C)} {Φ : Filesystem N C}
    (hcan : ∀ i, IsCanonicalSet (A i)) (hM : IsMerger A M)
    (happ : ∀ i, SetApplicable (A i) Φ) : (execSet M Φ).isSome = true :=
  isSome_execSet_iff_setApplicable.mpr (setApplicable_of_isMerger hcan hM happ)

/-- Any canonical subset `C₀ ⊆ ⋃ᵢ Aᵢ` of jointly refluent canonical sets extends to a merger. -/
theorem exists_isMerger_superset {ι : Type*} [DecidableEq N] [DecidableEq C] [Fintype ι]
    {A : ι → Finset (Cmd N C)} (hjr : AreJointlyRefluent A)
    {C₀ : Finset (Cmd N C)} (hsub : C₀ ⊆ Finset.univ.biUnion A) (hcan : IsCanonicalSet C₀) :
    ∃ M : Finset (Cmd N C), C₀ ⊆ M ∧ IsMerger A M := by
  obtain ⟨M, hC₀M, hMU, hMcf, hMmax⟩ := exists_maximal_isConflictFree_superset
    (Finset.univ.biUnion A) C₀ hsub (isConflictFree_of_isCanonicalSet hcan)
  exact ⟨M, hC₀M, (isMerger_iff_maximal_isConflictFree hjr hMU).mpr ⟨hMcf, hMmax⟩⟩

/-- Every jointly refluent finite family of canonical command sets admits at least one merger. -/
theorem exists_isMerger {ι : Type*} [Finite ι]
    {A : ι → Finset (Cmd N C)} (hjr : AreJointlyRefluent A) :
    ∃ M : Finset (Cmd N C), IsMerger A M := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨M, _, hM⟩ := exists_isMerger_superset hjr (Finset.empty_subset _) isCanonicalSet_empty
  exact ⟨M, hM⟩

end ConflictAndMergers

/-! ### 3. Single-Command Canonical Extension and Conflict Graph Elimination -/

section GreedyAndConflictGraph

variable {N C : Type*} [ForestNamespace N]

private lemma isCanonicalSet_insert_of_subset [DecidableEq N] [DecidableEq C]
    {C₀ M : Finset (Cmd N C)} {σ : Cmd N C}
    (hC₀ : IsCanonicalSet C₀) (hM : IsCanonicalSet M) (hC₀M : C₀ ⊆ M) (hσM : σ ∈ M)
    (hpar_up : ∀ ⦃x : Cmd N C⦄ ⦃p : N⦄, x ∈ C₀ → IsProperAncestor x.node σ.node →
      ForestNamespace.parent σ.node = some p → ∃ ρ ∈ insert σ C₀, ρ.node = p)
    (hpar_down : ∀ ⦃y : Cmd N C⦄ ⦃p : N⦄, y ∈ C₀ → IsProperAncestor σ.node y.node →
      ForestNamespace.parent y.node = some p → ∃ ρ ∈ insert σ C₀, ρ.node = p) :
    IsCanonicalSet (insert σ C₀) := by
  have hinsM : insert σ C₀ ⊆ M := Finset.insert_subset hσM hC₀M
  rcases isCanonicalSet_iff_parent_connected.mp hM with ⟨hnull, hinj, _, hord⟩
  rcases isCanonicalSet_iff_parent_connected.mp hC₀ with ⟨_, _, hparC₀, _⟩
  refine isCanonicalSet_iff_parent_connected.mpr
    ⟨fun x hx ↦ hnull x (hinsM hx), fun x y hx hy hn ↦ hinj (hinsM hx) (hinsM hy) hn,
      fun x y p hx hy hxy hp ↦ ?_, fun x y hx hy hp ↦ hord (hinsM hx) (hinsM hy) hp⟩
  rcases Finset.mem_insert.mp hx with rfl | hxC <;> rcases Finset.mem_insert.mp hy with rfl | hyC
  · exact absurd hxy (isProperAncestor_irrefl _)
  · exact hpar_down hyC hxy hp
  · exact hpar_up hxC hxy hp
  · obtain ⟨ρ, hρ, hρp⟩ := hparC₀ hxC hyC hxy hp
    exact ⟨ρ, Finset.mem_insert_of_mem hρ, hρp⟩

/-- Any proper canonical subset `C₀ ⊂ M` of a canonical set `M` extends by a single command
`σ ∈ M \ C₀` while remaining canonical. -/
theorem exists_insert_isCanonicalSet_of_ssubset [DecidableEq N] [DecidableEq C]
    {C₀ M : Finset (Cmd N C)} (hC₀ : IsCanonicalSet C₀) (hM : IsCanonicalSet M) (hsub : C₀ ⊂ M) :
    ∃ σ ∈ M \ C₀, IsCanonicalSet (insert σ C₀) := by
  classical
  have hC₀M : C₀ ⊆ M := hsub.1
  have hne : (M \ C₀).Nonempty := Finset.sdiff_nonempty.mpr hsub.2
  let belowSet : Finset (Cmd N C) :=
    (M \ C₀).filter fun σ ↦ ∃ x ∈ C₀, IsProperAncestor x.node σ.node
  let aboveSet : Finset (Cmd N C) :=
    (M \ C₀).filter fun σ ↦ ∃ y ∈ C₀, IsProperAncestor σ.node y.node
  by_cases hbel : belowSet.Nonempty
  · obtain ⟨σ, hσ_bel, hmin⟩ := belowSet.exists_min_image (fun c ↦ depth c.node) hbel
    rcases Finset.mem_filter.mp hσ_bel with ⟨hσ_sdiff, x₀, hx₀, hx₀σ⟩
    have hσM : σ ∈ M := (Finset.mem_sdiff.mp hσ_sdiff).1
    refine ⟨σ, hσ_sdiff, isCanonicalSet_insert_of_subset hC₀ hM hC₀M hσM ?_ ?_⟩
    · intro x p hx h_xσ hp
      obtain ⟨ρ, hρM, hρp⟩ := (isCanonicalSet_iff_parent_connected.mp hM).2.2.1
        (hC₀M hx) hσM h_xσ hp
      by_cases hρC : ρ ∈ C₀
      · exact ⟨ρ, Finset.mem_insert_of_mem hρC, hρp⟩
      · exfalso
        have hxp_anc : IsAncestor x.node p := isAncestor_parent_of_isProperAncestor h_xσ hp
        rcases isAncestor_iff_isProperAncestor_or_eq.mp hxp_anc with hxp | hxp_eq
        · have hρ_bel : ρ ∈ belowSet := Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨hρM, hρC⟩, x, hx, hρp ▸ hxp⟩
          have hd_le := hmin ρ hρ_bel
          have hd_lt : depth p < depth σ.node := by
            have := depth_of_parent_eq_some hp; omega
          rw [hρp] at hd_le; omega
        · exact hρC (((isCanonicalSet_iff.mp hM).2.1 hρM (hC₀M hx)
            (hρp.trans hxp_eq.symm)) ▸ hx)
    · intro y p hy h_σy _
      obtain ⟨ρ, hρC, hρn⟩ := exists_node_of_isCanonicalSet_between hC₀ hx₀ hy hx₀σ h_σy
      exact absurd (((isCanonicalSet_iff.mp hM).2.1 (hC₀M hρC) hσM hρn) ▸ hρC)
        (Finset.mem_sdiff.mp hσ_sdiff).2
  · by_cases habv : aboveSet.Nonempty
    · obtain ⟨σ, hσ_abv, hmax⟩ := aboveSet.exists_max_image (fun c ↦ depth c.node) habv
      rcases Finset.mem_filter.mp hσ_abv with ⟨hσ_sdiff, y₀, hy₀, hσy₀⟩
      have hσM : σ ∈ M := (Finset.mem_sdiff.mp hσ_sdiff).1
      refine ⟨σ, hσ_sdiff, isCanonicalSet_insert_of_subset hC₀ hM hC₀M hσM ?_ ?_⟩
      · intro x _ hx h_xσ _
        exact absurd ⟨σ, Finset.mem_filter.mpr ⟨hσ_sdiff, x, hx, h_xσ⟩⟩ hbel
      · intro y p hy h_σy hp
        obtain ⟨ρ, hρM, hρp⟩ := (isCanonicalSet_iff_parent_connected.mp hM).2.2.1
          hσM (hC₀M hy) h_σy hp
        by_cases hρC : ρ ∈ C₀
        · exact ⟨ρ, Finset.mem_insert_of_mem hρC, hρp⟩
        · have hσp_anc : IsAncestor σ.node p := isAncestor_parent_of_isProperAncestor h_σy hp
          rcases isAncestor_iff_isProperAncestor_or_eq.mp hσp_anc with hσp | hσp_eq
          · exfalso
            have hpy : IsProperAncestor p y.node := isProperAncestor_of_parent_eq_some hp
            have hρ_abv : ρ ∈ aboveSet := Finset.mem_filter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨hρM, hρC⟩, y, hy, hρp ▸ hpy⟩
            have hd_le := hmax ρ hρ_abv
            have hd_lt : depth σ.node < depth p := depth_lt_of_isProperAncestor hσp
            rw [hρp] at hd_le; omega
          · exact ⟨σ, Finset.mem_insert_self σ C₀, hσp_eq⟩
    · obtain ⟨σ, hσ_sdiff⟩ := hne
      have hσM : σ ∈ M := (Finset.mem_sdiff.mp hσ_sdiff).1
      refine ⟨σ, hσ_sdiff, isCanonicalSet_insert_of_subset hC₀ hM hC₀M hσM ?_ ?_⟩
      · intro x _ hx h_xσ _
        exact absurd ⟨σ, Finset.mem_filter.mpr ⟨hσ_sdiff, x, hx, h_xσ⟩⟩ hbel
      · intro y _ hy h_σy _
        exact absurd ⟨σ, Finset.mem_filter.mpr ⟨hσ_sdiff, y, hy, h_σy⟩⟩ habv

/-- Any non-merger canonical subset `C₀ ⊆ ⋃ᵢ Aᵢ` can be extended by a single command from
`(⋃ᵢ Aᵢ) \ C₀` while remaining canonical. -/
theorem exists_insert_isCanonicalSet_of_not_isMerger {ι : Type*} [DecidableEq N] [DecidableEq C]
    [Fintype ι] {A : ι → Finset (Cmd N C)} (hjr : AreJointlyRefluent A)
    {C₀ : Finset (Cmd N C)} (hsub : C₀ ⊆ Finset.univ.biUnion A) (hcan : IsCanonicalSet C₀)
    (hnot : ¬ IsMerger A C₀) :
    ∃ σ ∈ (Finset.univ.biUnion A) \ C₀, IsCanonicalSet (insert σ C₀) := by
  obtain ⟨M, hC₀M, hM⟩ := exists_isMerger_superset hjr hsub hcan
  have hne : C₀ ≠ M := fun heq ↦ hnot (heq ▸ hM)
  obtain ⟨σ, hσ, hins⟩ := exists_insert_isCanonicalSet_of_ssubset hcan (isMerger_iff.mp hM).2.1
    (lt_of_le_of_ne hC₀M hne)
  exact ⟨σ, Finset.sdiff_subset_sdiff (isMerger_iff.mp hM).1 (Finset.Subset.refl C₀) hσ, hins⟩

/-- The conflict graph on a finite set of commands `U`, with edges connecting conflicting pairs. -/
def conflictGraph (U : Finset (Cmd N C)) : SimpleGraph U where
  Adj a b := InConflict a.1 b.1
  symm := ⟨fun _ _ h ↦ inConflict_symm.mp h⟩
  loopless := ⟨fun a h ↦ inConflict_irrefl a.1 h⟩

@[simp]
theorem conflictGraph_adj (U : Finset (Cmd N C)) (a b : U) :
    (conflictGraph U).Adj a b ↔ InConflict a.1 b.1 := Iff.rfl

/-- Independent sets of `conflictGraph U` coincide with conflict-free subsets of `U`. -/
theorem isIndepSet_conflictGraph_iff {U : Finset (Cmd N C)} {S : Finset U} :
    (conflictGraph U).IsIndepSet (S : Set U) ↔
      IsConflictFree (S.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  rw [SimpleGraph.isIndepSet_iff, isConflictFree_iff]
  constructor
  · intro hindep σ τ hσ hτ
    rcases Finset.mem_map.mp hσ with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp hτ with ⟨b, hb, rfl⟩
    by_cases hab : a = b
    · subst hab; exact inConflict_irrefl a.1
    · exact hindep ha hb hab
  · intro hcf a ha b hb _
    exact hcf (Finset.mem_map_of_mem _ ha) (Finset.mem_map_of_mem _ hb)

/-- Mergers of a jointly refluent family `A` correspond bijectively to maximal independent sets
of `conflictGraph (⋃ᵢ Aᵢ)`. -/
theorem isMerger_iff_maximal_isIndepSet_conflictGraph {ι : Type*} [DecidableEq N] [DecidableEq C]
    [Fintype ι] {A : ι → Finset (Cmd N C)} (hjr : AreJointlyRefluent A)
    (S : Finset (Finset.univ.biUnion A)) :
    IsMerger A (S.map ⟨Subtype.val, Subtype.val_injective⟩) ↔
      Maximal (conflictGraph (Finset.univ.biUnion A)).IsIndepSet
        (S : Set (Finset.univ.biUnion A)) := by
  classical
  let U := Finset.univ.biUnion A
  let emb : U ↪ Cmd N C := ⟨Subtype.val, Subtype.val_injective⟩
  have hSU : S.map emb ⊆ U := fun x hx ↦ by
    rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩; exact a.2
  rw [isMerger_iff_maximal_isConflictFree hjr hSU, SimpleGraph.isMaximalIndepSet_iff,
    isIndepSet_conflictGraph_iff]
  refine and_congr_right fun hcf ↦ ⟨fun hmax t ht hSt ↦ ?_, fun hmax M' hM'U hM'cf hSM' ↦ ?_⟩
  · intro x hx
    have hins_cf : IsConflictFree (insert x.1 (S.map emb)) := by
      rw [isConflictFree_iff] at hcf ⊢
      intro a b ha hb
      rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact inConflict_irrefl x.1
      · rcases Finset.mem_map.mp hb' with ⟨b', hb'S, rfl⟩
        by_cases hxb : x = b'
        · subst hxb; exact inConflict_irrefl x.1
        · exact ht hx (hSt hb'S) hxb
      · rcases Finset.mem_map.mp ha' with ⟨a', ha'S, rfl⟩
        by_cases hax : a' = x
        · rw [hax]; exact inConflict_irrefl x.1
        · exact ht (hSt ha'S) hx hax
      · exact hcf ha' hb'
    have heq := hmax (insert x.1 (S.map emb)) (Finset.insert_subset x.2 hSU) hins_cf
      (Finset.subset_insert _ _)
    have hx_mem : x.1 ∈ S.map emb := heq ▸ Finset.mem_insert_self x.1 _
    rcases Finset.mem_map.mp hx_mem with ⟨a, ha, ha_eq⟩
    exact Subtype.ext ha_eq ▸ ha
  · let S' : Finset U := U.attach.filter (fun x ↦ x.1 ∈ M')
    have hS'_map : S'.map emb = M' := by
      ext z; simp only [S', emb, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨a, ha, heq⟩ ↦ heq ▸ ha, fun hz ↦ ⟨⟨z, hM'U hz⟩, hz, rfl⟩⟩
    have hS'_ind : (conflictGraph U).IsIndepSet (S' : Set U) :=
      isIndepSet_conflictGraph_iff.mpr (hS'_map ▸ hM'cf)
    have hSS' : (S : Set U) ⊆ (S' : Set U) := fun a ha ↦ by
      simp only [Finset.mem_coe, S', Finset.mem_filter, Finset.mem_attach, true_and]
      exact hSM' (Finset.mem_map_of_mem emb ha)
    have hS'_sub : (S' : Set U) ⊆ (S : Set U) := hmax S' hS'_ind hSS'
    rw [← hS'_map, Finset.coe_inj.mp (Set.Subset.antisymm hS'_sub hSS')]

/-- Single conflict-resolution step on a pair `(W, S)` of chosen winners `W` and surviving
candidates `S`: pick conflicting `σ, τ ∈ S`, choose `w ∈ {σ, τ}`, add `w` to `W`, and remove
all commands in `S` conflicting with `w`. -/
def ConflictElimStep [DecidableEq N] [DecidableEq C]
    (p q : Finset (Cmd N C) × Finset (Cmd N C)) : Prop :=
  ∃ σ ∈ p.2, ∃ τ ∈ p.2, InConflict σ τ ∧
    ∃ w : Cmd N C, (w = σ ∨ w = τ) ∧
      ∃ S' : Finset (Cmd N C), (∀ x, x ∈ S' ↔ x ∈ p.2 ∧ ¬ InConflict w x) ∧
        q = (insert w p.1, S')

/-- Deterministic conflict-elimination step choosing `σ` (`chooseFirst = true`) or `τ`
(`chooseFirst = false`) and deleting all conflicting commands from `S`. -/
noncomputable def conflictElimStep [DecidableEq N] [DecidableEq C]
    (p : Finset (Cmd N C) × Finset (Cmd N C)) (σ τ : Cmd N C) (chooseFirst : Bool) :
    Finset (Cmd N C) × Finset (Cmd N C) := by
  classical
  let w := if chooseFirst then σ else τ
  exact (insert w p.1, p.2.filter (fun x ↦ ¬ InConflict w x))

theorem conflictElimStep_spec [DecidableEq N] [DecidableEq C]
    {p : Finset (Cmd N C) × Finset (Cmd N C)} {σ τ : Cmd N C}
    (hσ : σ ∈ p.2) (hτ : τ ∈ p.2) (hconf : InConflict σ τ) (chooseFirst : Bool) :
    ConflictElimStep p (conflictElimStep p σ τ chooseFirst) := by
  classical
  refine ⟨σ, hσ, τ, hτ, hconf, if chooseFirst then σ else τ, ?_,
    p.2.filter (fun x ↦ ¬ InConflict (if chooseFirst then σ else τ) x),
    fun x ↦ Finset.mem_filter, rfl⟩
  split_ifs <;> simp

/-- Each `ConflictElimStep` strictly decreases the number of surviving candidates. -/
theorem card_lt_of_conflictElimStep [DecidableEq N] [DecidableEq C]
    {p q : Finset (Cmd N C) × Finset (Cmd N C)} (h : ConflictElimStep p q) :
    q.2.card < p.2.card := by
  rcases h with ⟨σ, hσ, τ, hτ, hconf, w, hw, S', hS', rfl⟩
  refine Finset.card_lt_card ⟨fun x hx ↦ (hS' x).mp hx |>.1, fun hsub ↦ ?_⟩
  rcases hw with rfl | rfl
  · exact ((hS' τ).mp (hsub hτ)).2 hconf
  · exact ((hS' σ).mp (hsub hσ)).2 (inConflict_symm.mp hconf)

private def ConflictElimInv [DecidableEq N] [DecidableEq C] (U W S : Finset (Cmd N C)) : Prop :=
  W ⊆ S ∧ S ⊆ U ∧ IsConflictFree W ∧
    (∀ x ∈ S, ∀ w ∈ W, ¬ InConflict w x) ∧
    (∀ u ∈ U \ S, ∃ w ∈ W, InConflict w u)

private lemma conflictElimInv_init [DecidableEq N] [DecidableEq C] (U : Finset (Cmd N C)) :
    ConflictElimInv U ∅ U :=
  ⟨Finset.empty_subset U, Finset.Subset.refl U, isConflictFree_empty,
    fun _ _ _ hw ↦ absurd hw (Finset.notMem_empty _),
    fun _ hu ↦ absurd hu (by simp)⟩

private lemma conflictElimInv_step [DecidableEq N] [DecidableEq C] {U : Finset (Cmd N C)}
    {p q : Finset (Cmd N C) × Finset (Cmd N C)}
    (hinv : ConflictElimInv U p.1 p.2) (hstep : ConflictElimStep p q) :
    ConflictElimInv U q.1 q.2 := by
  rcases hinv with ⟨hWS, hSU, hWcf, hno_SW, hcov⟩
  rcases hstep with ⟨σ, hσ, τ, hτ, _, w, hw, S', hS', rfl⟩
  have hwS : w ∈ p.2 := hw.elim (· ▸ hσ) (· ▸ hτ)
  refine ⟨?_, (fun x hx ↦ hSU ((hS' x).mp hx).1), ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with hx_eq | hxW
    · rw [hx_eq]; exact (hS' w).mpr ⟨hwS, inConflict_irrefl w⟩
    · exact (hS' x).mpr ⟨hWS hxW, fun hconf ↦ hno_SW w hwS x hxW (inConflict_symm.mp hconf)⟩
  · rw [isConflictFree_iff] at hWcf ⊢
    intro a b ha hb
    rcases Finset.mem_insert.mp ha with ha_eq | haW <;>
      rcases Finset.mem_insert.mp hb with hb_eq | hbW
    · rw [ha_eq, hb_eq]; exact inConflict_irrefl w
    · rw [ha_eq]; exact fun hconf ↦ hno_SW w hwS b hbW (inConflict_symm.mp hconf)
    · rw [hb_eq]; exact fun hconf ↦ hno_SW w hwS a haW hconf
    · exact hWcf haW hbW
  · intro x hx w₀ hw₀
    have hx' := (hS' x).mp hx
    rcases Finset.mem_insert.mp hw₀ with rfl | hw₀W
    · exact hx'.2
    · exact hno_SW x hx'.1 w₀ hw₀W
  · intro u hu
    rcases Finset.mem_sdiff.mp hu with ⟨huU, hu_not⟩
    by_cases huS : u ∈ p.2
    · refine ⟨w, Finset.mem_insert_self w p.1, ?_⟩
      by_contra hnc; exact hu_not ((hS' u).mpr ⟨huS, hnc⟩)
    · obtain ⟨w₀, hw₀W, hconf⟩ := hcov u (Finset.mem_sdiff.mpr ⟨huU, huS⟩)
      exact ⟨w₀, Finset.mem_insert_of_mem hw₀W, hconf⟩

/-- Any terminal conflict-free state reached from `(∅, ⋃ᵢ Aᵢ)` via conflict-edge elimination
yields a merger of `A`. -/
theorem isMerger_of_conflictElim_terminal {ι : Type*} [DecidableEq N] [DecidableEq C]
    [Fintype ι] {A : ι → Finset (Cmd N C)} (hjr : AreJointlyRefluent A)
    {W S : Finset (Cmd N C)}
    (hreach : Relation.ReflTransGen ConflictElimStep (∅, Finset.univ.biUnion A) (W, S))
    (hterm : IsConflictFree S) : IsMerger A S := by
  have hinv : ConflictElimInv (Finset.univ.biUnion A) W S := by
    suffices hgen : ∀ q, Relation.ReflTransGen ConflictElimStep (∅, Finset.univ.biUnion A) q →
        ConflictElimInv (Finset.univ.biUnion A) q.1 q.2 from hgen (W, S) hreach
    intro q hq; induction hq with
    | refl => exact conflictElimInv_init _
    | tail _ hstep ih => exact conflictElimInv_step ih hstep
  rcases hinv with ⟨hWS, hSU, _, _, hcov⟩
  refine (isMerger_iff_maximal_isConflictFree hjr hSU).mpr ⟨hterm, fun M' hM'U hM'cf hSM' ↦ ?_⟩
  refine Finset.Subset.antisymm (fun u huM' ↦ ?_) hSM'
  by_contra huS
  obtain ⟨w, hwW, hconf⟩ := hcov u (Finset.mem_sdiff.mpr ⟨hM'U huM', huS⟩)
  exact (isConflictFree_iff.mp hM'cf) (hSM' (hWS hwW)) huM' hconf

/-- Every merger `M` of jointly refluent sets `Aᵢ` can be reached as the surviving vertex set
by iterative conflict-edge elimination starting from `(∅, ⋃ᵢ Aᵢ)`. -/
theorem exists_conflictElim_to_isMerger {ι : Type*} [DecidableEq N] [DecidableEq C]
    [Fintype ι] {A : ι → Finset (Cmd N C)} (hjr : AreJointlyRefluent A)
    {M : Finset (Cmd N C)} (hM : IsMerger A M) :
    ∃ W : Finset (Cmd N C),
      Relation.ReflTransGen ConflictElimStep (∅, Finset.univ.biUnion A) (W, M) := by
  classical
  let U := Finset.univ.biUnion A
  obtain ⟨hMU, _, _⟩ := isMerger_iff.mp hM
  obtain ⟨hMcf, hMmax⟩ := (isMerger_iff_maximal_isConflictFree hjr hMU).mp hM
  suffices hgen : ∀ (k : ℕ) (W S : Finset (Cmd N C)),
      ConflictElimInv U W S → W ⊆ M → M ⊆ S → (S \ M).card = k →
      ∃ W' : Finset (Cmd N C), Relation.ReflTransGen ConflictElimStep (W, S) (W', M) from
    hgen (U \ M).card ∅ U (conflictElimInv_init U) (Finset.empty_subset M) hMU rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro W S hinv hWM hMS hcard
    by_cases hzero : (S \ M).card = 0
    · have hSM : S = M := Finset.Subset.antisymm
        (fun x hxS ↦ by_contra fun hxM ↦ by
          have := Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxS, hxM⟩⟩; omega) hMS
      exact ⟨W, hSM ▸ .refl⟩
    · obtain ⟨x, hx_sdiff⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hzero)
      rcases Finset.mem_sdiff.mp hx_sdiff with ⟨hxS, hxM⟩
      obtain ⟨w, hwM, hconf⟩ := exists_mem_inConflict_of_not_mem_maximal hMU hMcf hMmax
        (hinv.2.1 hxS) hxM
      let S' := S.filter (fun z ↦ ¬ InConflict w z)
      have hstep : ConflictElimStep (W, S) (insert w W, S') :=
        ⟨w, hMS hwM, x, hxS, hconf, w, Or.inl rfl, S', fun z ↦ Finset.mem_filter, rfl⟩
      have hinv' := conflictElimInv_step hinv hstep
      have hW'M : insert w W ⊆ M := Finset.insert_subset hwM hWM
      have hMS' : M ⊆ S' := fun m hm ↦
        Finset.mem_filter.mpr ⟨hMS hm, (isConflictFree_iff.mp hMcf) hwM hm⟩
      have hsub_sdiff : S' \ M ⊂ S \ M := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset_sdiff
          (Finset.filter_subset _ _) (Finset.Subset.refl M), fun heq ↦ ?_⟩
        have hx_in : x ∈ S' \ M := heq ▸ hx_sdiff
        exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx_in).1).2 hconf
      obtain ⟨W', hrest⟩ := ih (S' \ M).card (hcard ▸ Finset.card_lt_card hsub_sdiff)
        (insert w W) S' hinv' hW'M hMS' rfl
      exact ⟨W', .head hstep hrest⟩

end GreedyAndConflictGraph

end Papers.arxiv_2302_09666
end
