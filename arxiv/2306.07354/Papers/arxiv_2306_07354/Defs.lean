module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fahimeh Khosh-Ahang Ghasr, "Vertex
   decomposability, shellability and Cohen-Macaulayness of graphs upon graph operations",
   arXiv:2306.07354, https://arxiv.org/abs/2306.07354. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
public import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Combinatorics.SimpleGraph.SpacingCoarsening
import Mathlib.Data.Finset.Sort

/-!
# Foundations for Vertex Decomposability, Shellability, and Graph Operations

This module develops the combinatorial graph-theoretic definitions, structural characterizations,
and graph-operation constructors for Fahimeh Khosh-Ahang Ghasr's
*"Vertex decomposability, shellability and Cohen-Macaulayness of graphs upon graph operations"*
(`arXiv:2306.07354v1`), proved under standard Lean axioms.

1. **Cycle-freeness, unmixedness, and closed-neighborhood helpers**:
   `IsCycleFree`, `IsUnmixedGraph` (all maximal independent sets have equal cardinality),
   `isIndepSet_insert`, `isIndepSet_insert_iff`, `isIndepSet_induce_iff`,
   `isIndepSet_induce_preimage`, `maximal_isIndepSet_induce_iff`,
   `maximal_isIndepSet_induce_compl_singleton_iff`,
   `maximal_isIndepSet_induce_compl_singleton_cases`, and cross-universe isomorphism transport
   (`Iso.induce`, `Iso.induce_compl_singleton`, `Iso.induce_compl_closedNeighborSet`,
   `isoInduceOfEq`, `Iso.induceComplSingleton`, `Iso.induceComplClosedNeighborSet`) for induced
   deletions $G \setminus x$ and $G \setminus N_G[x]$.
2. **Shedding vertices and vertex decomposability**:
   `IsSheddingVertex` (no independent set in $G \setminus N_G[x]$ is a maximal independent set of
   $G \setminus x$), `isSheddingVertex_iff_maximal`, and the $C_5$-free shedding characterization
   `\cite[Lemma 2.3]{FS}` (`isSheddingVertex_of_closedNeighborSet_subset` and
   `exists_closedNeighborSet_subset_of_isSheddingVertex`).
   `IsVertexDecomposable` (Woodroofe's recursive definition: either $G = \perp$ or $G$ has a
   shedding vertex $x$ with $G \setminus x$ and $G \setminus N_G[x]$ vertex decomposable),
   cross-universe isomorphism invariance, base cases (`⊥`, `⊤`), and link hereditariness.
3. **Nonpure graph shellings (`IsGraphShelling`, `IsShellableGraph`)**:
   A nonpure shelling of a simple graph $G$ is an ordering $F_0, \dots, F_{m-1}$ of all maximal
   independent sets (facets of $\Delta_G$) such that whenever $i < j$, there exist
   $v \in F_j \setminus F_i$ and $l < j$ with $F_j \setminus F_l = \{v\}$. We establish
   isomorphism invariance, link hereditariness, and `IsVertexDecomposable.isShellableGraph`.
4. **Graph-operation constructors**:
   Alongside `SimpleGraph.join` and `SimpleGraph.subst` from
   `PaperLib.Combinatorics.StructuralDecomposition.Modular` and `SimpleGraph.corona` from
   `PaperLib.Combinatorics.FailedZeroForcing.Products`, we define the rooted product
   `rootedProd G H root` on `Σ x : V, W x` and the family corona `familyCorona G H` on
   `V ⊕ (Σ x : V, W x)`, together with `familyCoronaIsoRootedProd` and `familyCoronaConstIso`.

## Main declarations

- `Papers.arxiv_2306_07354.IsCycleFree`, `Papers.arxiv_2306_07354.IsUnmixedGraph`.
- `Papers.arxiv_2306_07354.IsSheddingVertex`,
  `Papers.arxiv_2306_07354.exists_closedNeighborSet_subset_of_isSheddingVertex`.
- `Papers.arxiv_2306_07354.IsVertexDecomposable`,
  `Papers.arxiv_2306_07354.IsGraphShelling`,
  `Papers.arxiv_2306_07354.IsShellableGraph`,
  `Papers.arxiv_2306_07354.IsVertexDecomposable.isShellableGraph`.
- `Papers.arxiv_2306_07354.rootedProd`, `Papers.arxiv_2306_07354.familyCorona`,
  `Papers.arxiv_2306_07354.familyCoronaIsoRootedProd`,
  `Papers.arxiv_2306_07354.familyCoronaConstIso`.

## Source correspondence

- Section 1 (`arXiv:2306.07354`): `IsUnmixedGraph`, `IsSheddingVertex`,
  `IsVertexDecomposable`, `IsGraphShelling`, `IsShellableGraph`,
  `IsVertexDecomposable.isShellableGraph`, and `\cite[Lemma 2.3]{FS}`
  (`exists_closedNeighborSet_subset_of_isSheddingVertex`).
- Section 2 (`arXiv:2306.07354`): graph-operation definitions for Sections 2.2–2.6 (`rootedProd`,
  `familyCorona`, `familyCoronaIsoRootedProd`, and `familyCoronaConstIso`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_07354

/-! ### 1. Cycle-freeness, Unmixedness, and Deletion Subgraphs -/

section BasicGraphNotions

universe u v
variable {V : Type u} {W : Type v}

/-- A simple graph `G` is `$C_n$-free$` (`IsCycleFree n G`) if `G` contains no simple cycle of
length `n` (equivalently `¬ (cycleGraph n ⊑ G)` when `3 ≤ n`). -/
@[expose]
def IsCycleFree (n : ℕ) (G : SimpleGraph V) : Prop :=
  ¬ ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = n

lemma isCycleFree_def (n : ℕ) (G : SimpleGraph V) :
    IsCycleFree n G = ¬ ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = n := rfl

@[simp, grind =]
lemma isCycleFree_iff {n : ℕ} {G : SimpleGraph V} :
    IsCycleFree n G ↔ ¬ ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = n := Iff.rfl

theorem isCycleFree_iff_not_isContained {n : ℕ} (hn : 3 ≤ n) {G : SimpleGraph V} :
    IsCycleFree n G ↔ ¬ (SimpleGraph.IsContained (SimpleGraph.cycleGraph n) G) := by
  rw [SimpleGraph.cycleGraph_isContained_iff (by omega : 2 < n), isCycleFree_iff]

theorem Iso.isCycleFree_iff {n : ℕ} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsCycleFree n G ↔ IsCycleFree n H := by
  refine not_congr ⟨fun ⟨u, c, hc, hlen⟩ ↦ ?_, fun ⟨u, c, hc, hlen⟩ ↦ ?_⟩
  · exact ⟨e u, c.map e.toHom, hc.map e.injective, by simpa using hlen⟩
  · exact ⟨e.symm u, c.map e.symm.toHom, hc.map e.symm.injective, by simpa using hlen⟩

/-- Any induced subgraph of a `C_n`-free graph is `C_n`-free. -/
theorem IsCycleFree.induce {n : ℕ} {G : SimpleGraph V} (hG : IsCycleFree n G) (S : Set V) :
    IsCycleFree n (G.induce S) := by
  rintro ⟨u, c, hc, hlen⟩
  exact hG ⟨u.1, c.map (SimpleGraph.Embedding.induce S).toHom, hc.map Subtype.coe_injective,
    (SimpleGraph.Walk.length_map _ _).trans hlen⟩

/-- If `G` is `C_n`-free (`3 ≤ n`), then `G` contains no induced `n`-cycle. -/
theorem IsCycleFree.not_hasInducedCycle {n : ℕ} {G : SimpleGraph V} (hn : 3 ≤ n)
    (hG : IsCycleFree n G) : ¬ G.HasInducedCycle n := fun ⟨f⟩ ↦
  (isCycleFree_iff_not_isContained hn).mp hG ⟨f.toCopy⟩

theorem isCycleFree_three_iff_cliqueFree {G : SimpleGraph V} :
    IsCycleFree 3 G ↔ G.CliqueFree 3 := by
  rw [SimpleGraph.cliqueFree_three_iff_not_hasInducedCycle_three,
    SimpleGraph.hasInducedCycle_iff_isIndContained, SimpleGraph.cycleGraph_three_eq_top,
    SimpleGraph.top_isIndContained_iff_top_isContained, ← SimpleGraph.cycleGraph_three_eq_top,
    ← isCycleFree_iff_not_isContained le_rfl]

theorem isCycleFree_three_iff_isIndepSet_neighborSet {G : SimpleGraph V} :
    IsCycleFree 3 G ↔ ∀ v : V, G.IsIndepSet (G.neighborSet v) := by
  rw [isCycleFree_three_iff_cliqueFree]
  refine ⟨fun h v ↦ G.isIndepSet_neighborSet_of_triangleFree h v, fun h s hs ↦ ?_⟩
  classical
  obtain ⟨v, w, z, hvw, hvz, hwz, rfl⟩ := Finset.card_eq_three.mp hs.card_eq
  have hadj_vw : G.Adj v w := hs.isClique (by simp) (by simp) hvw
  have hadj_vz : G.Adj v z := hs.isClique (by simp) (by simp) hvz
  have hadj_wz : G.Adj w z := hs.isClique (by simp) (by simp) hwz
  exact h v hadj_vw hadj_vz hwz hadj_wz

/-- A simple graph `G` is unmixed (well-covered) if all maximal independent sets of `G` have the
same cardinality. -/
@[expose]
def IsUnmixedGraph (G : SimpleGraph V) : Prop :=
  ∀ ⦃S T : Set V⦄, Maximal G.IsIndepSet S → Maximal G.IsIndepSet T → S.ncard = T.ncard

lemma isUnmixedGraph_def (G : SimpleGraph V) :
    IsUnmixedGraph G =
      ∀ ⦃S T : Set V⦄, Maximal G.IsIndepSet S → Maximal G.IsIndepSet T → S.ncard = T.ncard := rfl

@[simp, grind =]
lemma isUnmixedGraph_iff {G : SimpleGraph V} :
    IsUnmixedGraph G ↔
      ∀ ⦃S T : Set V⦄, Maximal G.IsIndepSet S → Maximal G.IsIndepSet T → S.ncard = T.ncard :=
  Iff.rfl

private lemma maximal_isIndepSet_image_iso {V₁ : Type*} {V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e' : G₁ ≃g G₂) {S : Set V₁}
    (hS : Maximal G₁.IsIndepSet S) : Maximal G₂.IsIndepSet (e' '' S) := by
  rw [SimpleGraph.maximal_isIndepSet_iff_forall_exists_adj] at hS ⊢
  refine ⟨fun x hx y hy hxy hadj ↦ ?_, fun w hw ↦ ?_⟩
  · obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    exact hS.1 hu hv (fun huv ↦ hxy (congrArg e' huv)) (e'.map_adj_iff.mp hadj)
  · obtain ⟨u, hu, huw⟩ := hS.2 (e'.symm w) fun hs ↦ hw ⟨e'.symm w, hs, e'.apply_symm_apply w⟩
    refine ⟨e' u, ⟨u, hu, rfl⟩, ?_⟩
    simpa using e'.map_adj_iff.mpr huw

theorem Iso.isUnmixedGraph_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsUnmixedGraph G ↔ IsUnmixedGraph H := by
  refine ⟨fun h S T hS hT ↦ ?_, fun h S T hS hT ↦ ?_⟩
  · have hEq := h (maximal_isIndepSet_image_iso e.symm hS) (maximal_isIndepSet_image_iso e.symm hT)
    rwa [Set.ncard_image_of_injective _ e.symm.injective,
      Set.ncard_image_of_injective _ e.symm.injective] at hEq
  · have hEq := h (maximal_isIndepSet_image_iso e hS) (maximal_isIndepSet_image_iso e hT)
    rwa [Set.ncard_image_of_injective _ e.injective,
      Set.ncard_image_of_injective _ e.injective] at hEq

/-- The edgeless graph `(⊥ : SimpleGraph V)` is unmixed. -/
theorem isUnmixedGraph_bot (V : Type*) : IsUnmixedGraph (⊥ : SimpleGraph V) := by
  intro S T hS hT
  have hSu : S = Set.univ := Set.eq_univ_iff_forall.mpr fun v ↦
    hS.2 (fun _ _ _ _ h hadj ↦ hadj) (Set.subset_univ S) (Set.mem_univ v)
  have hTu : T = Set.univ := Set.eq_univ_iff_forall.mpr fun v ↦
    hT.2 (fun _ _ _ _ h hadj ↦ hadj) (Set.subset_univ T) (Set.mem_univ v)
  rw [hSu, hTu]

/-- The complete graph `(⊤ : SimpleGraph V)` is unmixed. -/
theorem isUnmixedGraph_top (V : Type*) : IsUnmixedGraph (⊤ : SimpleGraph V) := by
  intro S T hS hT
  rcases isEmpty_or_nonempty V with hEmpty | hNonempty
  · rw [Set.eq_empty_of_isEmpty S, Set.eq_empty_of_isEmpty T]
  · obtain ⟨v₀⟩ := hNonempty
    have hsing : ∀ ⦃A : Set V⦄, Maximal (⊤ : SimpleGraph V).IsIndepSet A → A.ncard = 1 := by
      intro A hA
      rw [SimpleGraph.maximal_isIndepSet_iff_forall_exists_adj] at hA
      have hne : A.Nonempty := by
        by_contra! hemp
        rw [hemp] at hA
        obtain ⟨u, hu, _⟩ := hA.2 v₀ (Set.notMem_empty v₀)
        exact hu
      obtain ⟨a, ha⟩ := hne
      have hsub : A = {a} := Set.Subset.antisymm (fun b hb ↦ by
        by_contra hba
        have hab : a ≠ b := fun h ↦ hba (Set.mem_singleton_iff.mpr h.symm)
        exact hA.1 ha hb hab ((SimpleGraph.top_adj a b).mpr hab))
        (Set.singleton_subset_iff.mpr ha)
      rw [hsub, Set.ncard_singleton]
    rw [hsing hS, hsing hT]

/-- In any simple graph `G`, adding a vertex `v` to an independent set `S` produces an
independent set iff `v` has no neighbor in `S`. -/
lemma isIndepSet_insert_iff {G : SimpleGraph V} {v : V} {S : Set V} :
    G.IsIndepSet (insert v S) ↔ G.IsIndepSet S ∧ ∀ u ∈ S, ¬ G.Adj v u := by
  refine ⟨fun h ↦ ⟨h.mono (Set.subset_insert v S), fun u hu hadj ↦ ?_⟩,
    fun ⟨hS, hno⟩ ↦ ?_⟩
  · exact h (Set.mem_insert v S) (Set.mem_insert_of_mem v hu) hadj.ne hadj
  · rintro a (rfl | ha) b (rfl | hb) hab
    · exact absurd rfl hab
    · exact hno b hb
    · exact fun hadj ↦ hno a ha hadj.symm
    · exact hS ha hb hab

lemma isIndepSet_insert {G : SimpleGraph V} {v : V} {S : Set V} (hS : G.IsIndepSet S)
    (hno : ∀ u ∈ S, ¬ G.Adj v u) : G.IsIndepSet (insert v S) :=
  isIndepSet_insert_iff.mpr ⟨hS, hno⟩

private lemma isIndepSet_singleton (G : SimpleGraph V) (v : V) : G.IsIndepSet ({v} : Set V) :=
  Set.pairwise_singleton _ _

/-- A subset `S` of `(G.induce U)` is an independent set iff `Subtype.val '' S` is independent
in `G`. -/
lemma isIndepSet_induce_iff {G : SimpleGraph V} {U : Set V} {S : Set ↥U} :
    (G.induce U).IsIndepSet S ↔ G.IsIndepSet (Subtype.val '' S) := by
  refine ⟨fun h x hx y hy hxy hadj ↦ ?_, fun h a ha b hb hab hadj ↦ ?_⟩
  · obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact h ha hb (fun h' ↦ hxy (congrArg Subtype.val h')) hadj
  · exact h (Set.mem_image_of_mem _ ha) (Set.mem_image_of_mem _ hb)
      (Subtype.coe_ne_coe.mpr hab) hadj

lemma isIndepSet_induce_preimage {G : SimpleGraph V} {U : Set V} {S : Set V}
    (hS : G.IsIndepSet S) : (G.induce U).IsIndepSet ((Subtype.val : ↥U → V) ⁻¹' S) := by
  rw [isIndepSet_induce_iff]
  exact hS.mono (Set.image_preimage_subset Subtype.val S)

/-- Transporting `Maximal G.IsIndepSet S` to an induced subgraph `G.induce U` when `S ⊆ U`. -/
lemma maximal_isIndepSet_induce_iff {G : SimpleGraph V} {U : Set V} {S : Set ↥U} :
    Maximal (G.induce U).IsIndepSet S ↔
      G.IsIndepSet (Subtype.val '' S) ∧
        ∀ w ∈ U, w ∉ Subtype.val '' S → ∃ u ∈ Subtype.val '' S, G.Adj u w := by
  rw [SimpleGraph.maximal_isIndepSet_iff_forall_exists_adj, isIndepSet_induce_iff]
  refine and_congr_right fun _ ↦ ⟨fun h w hwU hwS ↦ ?_, fun h w hwS ↦ ?_⟩
  · obtain ⟨u, huS, huw⟩ := h ⟨w, hwU⟩ fun hmem ↦ hwS ⟨⟨w, hwU⟩, hmem, rfl⟩
    exact ⟨u.1, ⟨u, huS, rfl⟩, huw⟩
  · obtain ⟨u, ⟨u', hu'S, rfl⟩, huw⟩ := h w.1 w.2 fun ⟨u', hu'S, hu'eq⟩ ↦
      hwS ((Subtype.ext hu'eq) ▸ hu'S)
    exact ⟨u', hu'S, huw⟩

/-- Maximal independent sets of `G \ x` whose elements all avoid `x`. -/
lemma maximal_isIndepSet_induce_compl_singleton_iff {G : SimpleGraph V} {x : V} {S : Set V}
    (hSx : x ∉ S) :
    Maximal (G.induce ({x}ᶜ : Set V)).IsIndepSet ((Subtype.val : ↥({x}ᶜ : Set V) → V) ⁻¹' S) ↔
      G.IsIndepSet S ∧ ∀ w, w ≠ x → w ∉ S → ∃ u ∈ S, G.Adj u w := by
  have himg : Subtype.val '' ((Subtype.val : ↥({x}ᶜ : Set V) → V) ⁻¹' S) = S := by
    rw [Set.image_preimage_eq_iff, Subtype.range_coe]
    intro s hs heq
    exact hSx (heq ▸ hs)
  rw [maximal_isIndepSet_induce_iff, himg]
  refine and_congr_right fun _ ↦ forall_congr' fun w ↦ ?_
  simp [Set.mem_compl_iff, Set.mem_singleton_iff]

/-- Every maximal independent set of `G \ x` is either maximal in `G`, or extends by `x` to a
maximal independent set of `G`. -/
lemma maximal_isIndepSet_induce_compl_singleton_cases {G : SimpleGraph V} {x : V} {S : Set V}
    (hSx : x ∉ S)
    (hmax : Maximal (G.induce ({x}ᶜ : Set V)).IsIndepSet
      ((Subtype.val : ↥({x}ᶜ : Set V) → V) ⁻¹' S)) :
    Maximal G.IsIndepSet S ∨ Maximal G.IsIndepSet (insert x S) := by
  obtain ⟨hS, hdom⟩ := (maximal_isIndepSet_induce_compl_singleton_iff hSx).mp hmax
  by_cases hadj : ∃ u ∈ S, G.Adj u x
  · left
    rw [SimpleGraph.maximal_isIndepSet_iff_forall_exists_adj]
    refine ⟨hS, fun w hw ↦ ?_⟩
    by_cases hwx : w = x
    · exact hwx ▸ hadj
    · exact hdom w hwx hw
  · push Not at hadj
    right
    rw [SimpleGraph.maximal_isIndepSet_iff_forall_exists_adj]
    refine ⟨isIndepSet_insert hS fun u hu hxu ↦ hadj u hu hxu.symm, fun w hw ↦ ?_⟩
    have hwx : w ≠ x := fun h ↦ hw (h ▸ Set.mem_insert x S)
    have hwS : w ∉ S := fun h ↦ hw (Set.mem_insert_of_mem x h)
    obtain ⟨u, huS, huw⟩ := hdom w hwx hwS
    exact ⟨u, Set.mem_insert_of_mem x huS, huw⟩

/-- Isomorphism `(G.induce U) ≃g (H.induce (e '' U))` induced by `e : G ≃g H`. -/
@[expose]
def Iso.induce {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (U : Set V) :
    G.induce U ≃g H.induce (e '' U) where
  toFun u := ⟨e u.1, u.1, u.2, rfl⟩
  invFun w := ⟨e.symm w.1, by
    obtain ⟨u, hu, huw⟩ := w.2
    simpa [← huw] using hu⟩
  left_inv u := Subtype.ext (e.symm_apply_apply u.1)
  right_inv w := Subtype.ext (e.apply_symm_apply w.1)
  map_rel_iff' {_ _} := e.map_adj_iff

@[simp]
lemma Iso.induce_apply {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (U : Set V)
    (u : ↥U) : (Iso.induce e U u).1 = e u.1 := rfl

@[simp]
lemma Iso.induce_symm_apply {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (U : Set V)
    (w : ↥(e '' U)) : ((Iso.induce e U).symm w).1 = e.symm w.1 := rfl

lemma Iso.induce_compl_singleton {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (x : V) :
    e '' ({x}ᶜ : Set V) = ({e x}ᶜ : Set W) := by
  ext w
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, rfl⟩ heq
    exact hu (e.injective heq)
  · intro hw
    refine ⟨e.symm w, fun h ↦ hw ?_, e.apply_symm_apply w⟩
    exact (e.apply_symm_apply w).symm.trans (congrArg e h)

lemma Iso.induce_compl_closedNeighborSet {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (x : V) : e '' (G.closedNeighborSet x)ᶜ = (H.closedNeighborSet (e x))ᶜ := by
  rw [Set.image_compl_eq e.bijective, e.image_closedNeighborSet x]

/-- Convenience isomorphism `(G.induce U) ≃g (G.induce U')` when `U = U'`. -/
@[expose]
def isoInduceOfEq {G : SimpleGraph V} {U U' : Set V} (h : U = U') :
    G.induce U ≃g G.induce U' where
  toEquiv := Equiv.subtypeEquiv (Equiv.refl V) fun v ↦ by simp [h]
  map_rel_iff' := Iff.rfl

/-- Cross-universe deletion isomorphism `(G \ x) ≃g (H \ e x)` induced by `e : G ≃g H`. -/
@[expose]
def Iso.induceComplSingleton {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (x : V) :
    G.induce ({x}ᶜ : Set V) ≃g H.induce ({e x}ᶜ : Set W) :=
  (Iso.induce e ({x}ᶜ : Set V)).trans (isoInduceOfEq (Iso.induce_compl_singleton e x))

/-- Cross-universe link isomorphism `(G \ N_G[x]) ≃g (H \ N_H[e x])` induced by `e : G ≃g H`. -/
@[expose]
def Iso.induceComplClosedNeighborSet {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (x : V) :
    G.induce (G.closedNeighborSet x)ᶜ ≃g H.induce (H.closedNeighborSet (e x))ᶜ :=
  (Iso.induce e (G.closedNeighborSet x)ᶜ).trans
    (isoInduceOfEq (Iso.induce_compl_closedNeighborSet e x))

end BasicGraphNotions

/-! ### 2. Shedding Vertices and Vertex Decomposability -/

section VertexDecomposability

universe u v
variable {V : Type u} {W : Type v}

/-- A vertex `x` of `G` is a **shedding vertex** (`G.IsSheddingVertex x`) if no independent set
of `G \ N_G[x]` is a maximal independent set of `G \ x`. -/
@[expose]
def IsSheddingVertex (G : SimpleGraph V) (x : V) : Prop :=
  ∀ S : Set V, S ⊆ (G.closedNeighborSet x)ᶜ → G.IsIndepSet S →
    ¬ Maximal (G.induce ({x}ᶜ : Set V)).IsIndepSet
      ((Subtype.val : ↥({x}ᶜ : Set V) → V) ⁻¹' S)

lemma isSheddingVertex_def (G : SimpleGraph V) (x : V) :
    IsSheddingVertex G x =
      ∀ S : Set V, S ⊆ (G.closedNeighborSet x)ᶜ → G.IsIndepSet S →
        ¬ Maximal (G.induce ({x}ᶜ : Set V)).IsIndepSet
          ((Subtype.val : ↥({x}ᶜ : Set V) → V) ⁻¹' S) := rfl

lemma isSheddingVertex_iff {G : SimpleGraph V} {x : V} :
    IsSheddingVertex G x ↔
      ∀ S : Set V, S ⊆ (G.closedNeighborSet x)ᶜ → G.IsIndepSet S →
        ∃ w, w ≠ x ∧ w ∉ S ∧ ∀ u ∈ S, ¬ G.Adj u w := by
  refine ⟨fun h S hsub hSind ↦ ?_, fun h S hsub hSind hmax ↦ ?_⟩
  · have hxS : x ∉ S := fun hx ↦ hsub hx (G.self_mem_closedNeighborSet x)
    have hnot := h S hsub hSind
    rw [maximal_isIndepSet_induce_compl_singleton_iff hxS] at hnot
    push Not at hnot
    exact hnot hSind
  · have hxS : x ∉ S := fun hx ↦ hsub hx (G.self_mem_closedNeighborSet x)
    rw [maximal_isIndepSet_induce_compl_singleton_iff hxS] at hmax
    obtain ⟨w, hwx, hwS, hno⟩ := h S hsub hSind
    obtain ⟨u, huS, huw⟩ := hmax.2 w hwx hwS
    exact hno u huS huw

private lemma exists_maximal_indepSet_superset {G : SimpleGraph V} {U : Set V} {S : Set ↥U}
    (hS : (G.induce U).IsIndepSet S) :
    ∃ M : Set ↥U, S ⊆ M ∧ Maximal (G.induce U).IsIndepSet M := by
  refine zorn_subset_nonempty {A | (G.induce U).IsIndepSet A} (fun c hc hchain _ ↦ ?_) S hS
  refine ⟨⋃₀ c, fun a ha b hb hab hadj ↦ ?_, fun A hAc ↦ Set.subset_sUnion_of_mem hAc⟩
  obtain ⟨A, hAc, haA⟩ := Set.mem_sUnion.mp ha
  obtain ⟨B, hBc, hbB⟩ := Set.mem_sUnion.mp hb
  rcases hchain.total hAc hBc with hAB | hBA
  · exact hc hBc (hAB haA) hbB hab hadj
  · exact hc hAc haA (hBA hbB) hab hadj

/-- A vertex `x` is a shedding vertex iff for every maximal independent set `S` of `G \ N_G[x]`,
there exists a neighbor `y ∈ G.neighborSet x` such that `S ∪ {y}` is independent (equivalently,
no vertex of `S` is adjacent to `y`). -/
theorem isSheddingVertex_iff_maximal {G : SimpleGraph V} {x : V} :
    IsSheddingVertex G x ↔
      ∀ S : Set V, S ⊆ (G.closedNeighborSet x)ᶜ →
        Maximal (G.induce (G.closedNeighborSet x)ᶜ).IsIndepSet
          ((Subtype.val : ↥(G.closedNeighborSet x)ᶜ → V) ⁻¹' S) →
        ∃ y ∈ G.neighborSet x, ∀ u ∈ S, ¬ G.Adj u y := by
  refine ⟨fun h S hsub hmaxS ↦ ?_, fun h S hsub hSind hmaxX ↦ ?_⟩
  · have heq : Subtype.val '' ((Subtype.val : ↥(G.closedNeighborSet x)ᶜ → V) ⁻¹' S) = S := by
      rw [Set.image_preimage_eq_iff, Subtype.range_coe]
      exact hsub
    have hSind : G.IsIndepSet S := by
      have hi := (isIndepSet_induce_iff).mp hmaxS.prop
      rwa [heq] at hi
    obtain ⟨w, hwx, hwS, hno⟩ := isSheddingVertex_iff.mp h S hsub hSind
    refine ⟨w, ?_, hno⟩
    by_contra hwNx
    have hw_in : w ∈ (G.closedNeighborSet x)ᶜ := fun hm ↦
      (SimpleGraph.mem_closedNeighborSet G x w).mp hm |>.elim hwx hwNx
    have hwImg : w ∉ Subtype.val '' ((Subtype.val : ↥(G.closedNeighborSet x)ᶜ → V) ⁻¹' S) := by
      rw [heq]; exact hwS
    have hdom := (maximal_isIndepSet_induce_iff.mp hmaxS).2 w hw_in hwImg
    rw [heq] at hdom
    obtain ⟨u, huS, huw⟩ := hdom
    exact hno u huS huw
  · classical
    have hxS : x ∉ S := fun hx ↦ hsub hx (G.self_mem_closedNeighborSet x)
    obtain ⟨M, hSM, hMmax⟩ := exists_maximal_indepSet_superset (isIndepSet_induce_preimage hSind)
    let T : Set V := Subtype.val '' M
    have hTsub : T ⊆ (G.closedNeighborSet x)ᶜ := fun _ ⟨a, _, ha⟩ ↦ ha ▸ a.2
    have hMpre : (Subtype.val : ↥(G.closedNeighborSet x)ᶜ → V) ⁻¹' T = M :=
      Set.preimage_image_eq M Subtype.val_injective
    obtain ⟨y, hyNx, hyno⟩ := h T hTsub (hMpre ▸ hMmax)
    have hyx : y ≠ x := G.ne_of_adj hyNx.symm
    have hyT : y ∉ T := fun hy ↦ hTsub hy (Or.inr hyNx)
    have hyS : y ∉ S := fun hy ↦ by
      apply hyT
      refine ⟨⟨y, hsub hy⟩, hSM hy, rfl⟩
    obtain ⟨u, huS, huy⟩ :=
      ((maximal_isIndepSet_induce_compl_singleton_iff hxS).mp hmaxX).2 y hyx hyS
    have huT : u ∈ T := ⟨⟨u, hsub huS⟩, hSM huS, rfl⟩
    exact hyno u huT huy

/-- Equivalently, `x` is a shedding vertex iff no independent set of `G \ N_G[x]` is maximal in
`G \ x`; subtype formulation directly on `↥(G.closedNeighborSet x)ᶜ`. -/
theorem isSheddingVertex_iff_exists_adj_of_subtype {G : SimpleGraph V} {x : V} :
    IsSheddingVertex G x ↔
      ∀ M : Set ↥(G.closedNeighborSet x)ᶜ,
        Maximal (G.induce (G.closedNeighborSet x)ᶜ).IsIndepSet M →
        ∃ y ∈ G.neighborSet x, ∀ u ∈ M, ¬ G.Adj u.1 y := by
  rw [isSheddingVertex_iff_maximal]
  refine ⟨fun h M hM ↦ ?_, fun h S hsub hS ↦ ?_⟩
  · let T : Set V := Subtype.val '' M
    have hTsub : T ⊆ (G.closedNeighborSet x)ᶜ := fun _ ⟨a, _, ha⟩ ↦ ha ▸ a.2
    have hMpre : (Subtype.val : ↥(G.closedNeighborSet x)ᶜ → V) ⁻¹' T = M :=
      Set.preimage_image_eq M Subtype.val_injective
    obtain ⟨y, hyNx, hyno⟩ := h T hTsub (hMpre ▸ hM)
    exact ⟨y, hyNx, fun u huM ↦ hyno u.1 ⟨u, huM, rfl⟩⟩
  · obtain ⟨y, hyNx, hyno⟩ := h ((Subtype.val : ↥(G.closedNeighborSet x)ᶜ → V) ⁻¹' S) hS
    refine ⟨y, hyNx, fun u huS ↦ hyno ⟨u, hsub huS⟩ huS⟩

theorem Iso.isSheddingVertex_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {x : V} :
    IsSheddingVertex G x ↔ IsSheddingVertex H (e x) := by
  rw [Papers.arxiv_2306_07354.isSheddingVertex_iff,
    Papers.arxiv_2306_07354.isSheddingVertex_iff]
  constructor
  · intro h S hSsub hSind
    let S' : Set V := e.symm '' S
    have hS'sub : S' ⊆ (G.closedNeighborSet x)ᶜ := by
      rintro u ⟨w, hwS, rfl⟩ hmem
      apply hSsub hwS
      have hmem' : e (e.symm w) ∈ H.closedNeighborSet (e x) := by
        simpa [← e.image_closedNeighborSet x] using Set.mem_image_of_mem e hmem
      simpa [e.apply_symm_apply] using hmem'
    have hS'ind : G.IsIndepSet S' := by
      rintro _ ⟨a, haS, rfl⟩ _ ⟨b, hbS, rfl⟩ hab hadj
      exact hSind haS hbS (fun h' ↦ hab (congrArg e.symm h'))
        (by simpa [e.apply_symm_apply] using e.map_adj_iff.mpr hadj)
    obtain ⟨w, hwx, hwS', hno⟩ := h S' hS'sub hS'ind
    refine ⟨e w, fun heq ↦ hwx (e.injective heq), fun hwS ↦ hwS' ⟨e w, hwS, e.symm_apply_apply w⟩,
      fun u huS hadj ↦ ?_⟩
    exact hno (e.symm u) ⟨u, huS, rfl⟩ (by simpa using e.map_adj_iff.mp (by simpa using hadj))
  · intro h S hSsub hSind
    let S' : Set W := e '' S
    have hS'sub : S' ⊆ (H.closedNeighborSet (e x))ᶜ := by
      rintro w ⟨u, huS, rfl⟩ hmem
      apply hSsub huS
      rw [← e.image_closedNeighborSet x] at hmem
      obtain ⟨u', hu'N, heq⟩ := hmem
      exact e.injective heq ▸ hu'N
    have hS'ind : H.IsIndepSet S' := by
      rintro _ ⟨a, haS, rfl⟩ _ ⟨b, hbS, rfl⟩ hab hadj
      exact hSind haS hbS (fun h' ↦ hab (congrArg e h')) (e.map_adj_iff.mp hadj)
    obtain ⟨w, hwx, hwS', hno⟩ := h S' hS'sub hS'ind
    refine ⟨e.symm w, fun heq ↦ hwx (by simp [← heq]),
      fun hwS ↦ hwS' ⟨e.symm w, hwS, e.apply_symm_apply w⟩, fun u huS hadj ↦ ?_⟩
    exact hno (e u) ⟨u, huS, rfl⟩ (by simpa [e.apply_symm_apply] using e.map_adj_iff.mpr hadj)

/-- Sufficient condition for shedding: if `y ∈ N_G(x)` satisfies `N_G[y] ⊆ N_G[x]`, then `x` is
a shedding vertex of `G`. -/
theorem isSheddingVertex_of_closedNeighborSet_subset {G : SimpleGraph V} {x y : V}
    (hxy : G.Adj x y) (hsub : G.closedNeighborSet y ⊆ G.closedNeighborSet x) :
    IsSheddingVertex G x := by
  rw [isSheddingVertex_iff]
  intro S hSsub _
  refine ⟨y, hxy.ne', fun hyS ↦ hSsub hyS (Or.inr hxy), fun u huS huy ↦ ?_⟩
  exact hSsub huS (hsub (Or.inr huy.symm))

/-- If `x` is simplicial and `G.Adj x y`, then `y` is a shedding vertex of `G`. -/
theorem isSheddingVertex_of_isSimplicial_adj {G : SimpleGraph V} {x y : V}
    (hx : G.IsSimplicial x) (hxy : G.Adj x y) : IsSheddingVertex G y := by
  refine isSheddingVertex_of_closedNeighborSet_subset hxy.symm fun z hz ↦ ?_
  rcases hz with rfl | hxz
  · exact Or.inr hxy.symm
  · by_cases hzy : z = y
    · exact Or.inl hzy
    · exact Or.inr (hx hxy hxz (Ne.symm hzy))

/-- **Khosh-Ahang–Moradi Lemma**: if `G` is `$C_5$-free` (contains no `5`-cycle subgraph),
`N_G(x)` is finite, and `x` is a shedding vertex of `G`, then there exists `y ∈ N_G(x)` such that
`N_G[y] ⊆ N_G[x]`. -/
theorem exists_closedNeighborSet_subset_of_isSheddingVertex {G : SimpleGraph V} {x : V}
    (hfin : (G.neighborSet x).Finite) (hC5 : IsCycleFree 5 G) (hx : IsSheddingVertex G x) :
    ∃ y ∈ G.neighborSet x, G.closedNeighborSet y ⊆ G.closedNeighborSet x := by
  classical
  by_contra hno
  push Not at hno
  let D : Set V → Set V := fun S ↦ {y ∈ G.neighborSet x | ∃ u ∈ S, G.Adj u y}
  let 𝒞 : Set ℕ := {k : ℕ | ∃ S : Set V,
    S ⊆ (G.closedNeighborSet x)ᶜ ∧ G.IsIndepSet S ∧ (D S).ncard = k}
  have h𝒞_ne : 𝒞.Nonempty :=
    ⟨0, ∅, Set.empty_subset _, Set.pairwise_empty _, by simp [D]⟩
  have h𝒞_bdd : BddAbove 𝒞 := ⟨(G.neighborSet x).ncard, by
    rintro k ⟨S, _, _, rfl⟩
    exact Set.ncard_le_ncard (fun _ hy ↦ hy.1) hfin⟩
  have h𝒞_fin : 𝒞.Finite := Set.finite_iff_bddAbove.mpr h𝒞_bdd
  obtain ⟨kmax, ⟨S, hSsub, hSind, hkmax⟩, hmax_le⟩ :=
    h𝒞_fin.exists_maximalFor id 𝒞 h𝒞_ne
  have hD_ne : D S ≠ G.neighborSet x := by
    intro hDeq
    obtain ⟨M, hSM, hMmax⟩ := exists_maximal_indepSet_superset (isIndepSet_induce_preimage hSind)
    obtain ⟨y, hyNx, hyno⟩ := isSheddingVertex_iff_exists_adj_of_subtype.mp hx M hMmax
    have hyD : y ∈ D S := hDeq ▸ hyNx
    obtain ⟨_, u, huS, huy⟩ := hyD
    exact hyno ⟨u, hSsub huS⟩ (hSM huS) huy
  obtain ⟨y, hyNx, hyD⟩ : ∃ y ∈ G.neighborSet x, y ∉ D S := by
    by_contra! hall
    exact hD_ne (Set.Subset.antisymm (fun _ h ↦ h.1) fun v hv ↦ hall v hv)
  have hy_noS : ∀ u ∈ S, ¬ G.Adj u y := fun u huS huy ↦ hyD ⟨hyNx, u, huS, huy⟩
  obtain ⟨z, hzN, hzNx⟩ := Set.not_subset.mp (hno y hyNx)
  have hzy : z ≠ y := fun h ↦ hzNx (Or.inr (h ▸ hyNx))
  have hyz : G.Adj y z := hzN.resolve_left hzy
  have hw_no_Nx : ∀ w ∈ S, G.Adj w z → ∀ y₁ ∈ G.neighborSet x, ¬ G.Adj w y₁ := by
    intro w hwS hwz y₁ hy₁Nx hwy₁
    have hy₁y : y₁ ≠ y := fun h ↦ hy_noS w hwS (h ▸ hwy₁)
    have hwx : w ≠ x := fun h ↦ hSsub hwS (Or.inl h)
    have hzx : z ≠ x := fun h ↦ hzNx (Or.inl h)
    have hy₁x : y₁ ≠ x := G.ne_of_adj hy₁Nx.symm
    have hyx : y ≠ x := G.ne_of_adj hyNx.symm
    have hwy : w ≠ y := fun h ↦ hSsub hwS (Or.inr (h ▸ hyNx))
    have hzy₁ : z ≠ y₁ := fun h ↦ hzNx (Or.inr (h ▸ hy₁Nx))
    have hzw : z ≠ w := G.ne_of_adj hwz.symm
    let f : Fin 5 → V
      | 0 => x | 1 => y₁ | 2 => w | 3 => z | 4 => y
    have hf_inj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [f] at hij <;>
        first | rfl | exact absurd hij hy₁x.symm | exact absurd hij hwx.symm |
          exact absurd hij hzx.symm | exact absurd hij hyx.symm |
          exact absurd hij hy₁x | exact absurd hij hwy₁.ne' |
          exact absurd hij hzy₁.symm | exact absurd hij hy₁y |
          exact absurd hij hwx | exact absurd hij hwy₁.ne |
          exact absurd hij hzw.symm | exact absurd hij hwy |
          exact absurd hij hzx | exact absurd hij hzy₁ |
          exact absurd hij hzw | exact absurd hij hzy |
          exact absurd hij hyx | exact absurd hij hy₁y.symm |
          exact absurd hij hwy.symm | exact absurd hij hzy.symm
    let hf_copy : SimpleGraph.Copy (SimpleGraph.cycleGraph 5) G :=
      { toHom :=
        { toFun := f
          map_rel' := by
            intro i j hij
            fin_cases i <;> fin_cases j <;>
              first | exact absurd hij (by decide) | exact hy₁Nx | exact hyNx |
                exact hy₁Nx.symm | exact hwy₁.symm | exact hwy₁ | exact hwz |
                exact hwz.symm | exact hyz.symm | exact hyz | exact hyNx.symm }
        injective' := hf_inj }
    exact (isCycleFree_iff_not_isContained (by omega : 3 ≤ 5)).mp hC5 ⟨hf_copy⟩
  let S' : Set V := insert z {w ∈ S | ¬ G.Adj w z}
  have hS'sub : S' ⊆ (G.closedNeighborSet x)ᶜ := by
    rintro w (rfl | ⟨hwS, _⟩)
    · exact hzNx
    · exact hSsub hwS
  have hS'ind : G.IsIndepSet S' := by
    refine isIndepSet_insert (hSind.mono fun _ hw ↦ hw.1) fun u ⟨_, huz⟩ hzu ↦ huz hzu.symm
  have hD_sub : D S ⊆ D S' := by
    rintro y' ⟨hy'Nx, w, hwS, hwy'⟩
    refine ⟨hy'Nx, w, Or.inr ⟨hwS, fun hwz ↦ hw_no_Nx w hwS hwz y' hy'Nx hwy'⟩, hwy'⟩
  have hyD' : y ∈ D S' := ⟨hyNx, z, Or.inl rfl, hyz.symm⟩
  have hlt : (D S).ncard < (D S').ncard :=
    Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨hD_sub, fun h ↦ hyD (h ▸ hyD')⟩)
      (hfin.subset fun _ hy' ↦ hy'.1)
  have hle : (D S').ncard ≤ kmax := by
    by_contra! hgt
    have heq := hmax_le ⟨S', hS'sub, hS'ind, rfl⟩ (Nat.le_of_lt hgt)
    change (D S').ncard ≤ kmax at heq
    omega
  omega

/-- Woodroofe's recursive definition of a **vertex decomposable** simple graph
(`IsVertexDecomposable`): either `G = ⊥` (totally disconnected) or there exists a shedding vertex
`x` such that both `G \ x` and `G \ N_G[x]` are vertex decomposable. -/
inductive IsVertexDecomposable : ∀ {V : Type u}, SimpleGraph V → Prop
  | of_bot {V : Type u} : IsVertexDecomposable (⊥ : SimpleGraph V)
  | of_shedding {V : Type u} {G : SimpleGraph V} (x : V)
      (hx : IsSheddingVertex G x)
      (hdel : IsVertexDecomposable (G.induce ({x}ᶜ : Set V)))
      (hlink : IsVertexDecomposable (G.induce (G.closedNeighborSet x)ᶜ)) :
      IsVertexDecomposable G

/-- Vertex decomposability is preserved under graph isomorphisms. -/
theorem Iso.isVertexDecomposable {V' : Type u} {W' : Type v}
    {G : SimpleGraph V'} {H : SimpleGraph W'}
    (hG : IsVertexDecomposable G) (e : G ≃g H) : IsVertexDecomposable H := by
  induction hG generalizing W' with
  | of_bot =>
    have hH : H = ⊥ := by
      ext u v
      simpa using e.symm.map_adj_iff (v := u) (w := v)
    rw [hH]
    exact .of_bot
  | @of_shedding V₁ G₁ x₁ hx hdel hlink ihdel ihlink =>
    exact .of_shedding (e x₁) ((Iso.isSheddingVertex_iff e).mp hx)
      (ihdel (Iso.induceComplSingleton e x₁))
      (ihlink (Iso.induceComplClosedNeighborSet e x₁))

theorem Iso.isVertexDecomposable_iff {V' : Type u} {W' : Type v}
    {G : SimpleGraph V'} {H : SimpleGraph W'}
    (e : G ≃g H) : IsVertexDecomposable G ↔ IsVertexDecomposable H :=
  ⟨fun h ↦ Iso.isVertexDecomposable h e, fun h ↦ Iso.isVertexDecomposable h e.symm⟩

/-- Every complete graph `⊤ : SimpleGraph V` on a finite vertex type is vertex decomposable. -/
theorem isVertexDecomposable_top_of_finite :
    ∀ n : ℕ, ∀ {V : Type u} [Finite V], Nat.card V = n →
      IsVertexDecomposable (⊤ : SimpleGraph V)
  | 0, V, _, hn => by
    have : IsEmpty V := by
      rcases isEmpty_or_nonempty V with h | h
      · exact h
      · exact absurd hn (Nat.card_pos.ne')
    have hbot : (⊤ : SimpleGraph V) = ⊥ := Subsingleton.elim _ _
    rw [hbot]; exact .of_bot
  | 1, V, _, hn => by
    have : Subsingleton V := (Finite.card_le_one_iff_subsingleton).mp (by omega)
    have hbot : (⊤ : SimpleGraph V) = ⊥ := Subsingleton.elim _ _
    rw [hbot]; exact .of_bot
  | n + 2, V, _, hn => by
    classical
    let _ := Fintype.ofFinite V
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by rw [← Nat.card_eq_fintype_card]; omega)
    obtain ⟨x⟩ := hne
    have hnt : ∃ y : V, y ≠ x := by
      have hcard : 1 < Fintype.card V := by rw [← Nat.card_eq_fintype_card]; omega
      obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp hcard
      by_cases hax : a = x
      · exact ⟨b, fun h ↦ hab (hax.trans h.symm)⟩
      · exact ⟨a, hax⟩
    obtain ⟨y, hyx⟩ := hnt
    have hshed : IsSheddingVertex (⊤ : SimpleGraph V) x :=
      isSheddingVertex_of_closedNeighborSet_subset ((SimpleGraph.top_adj x y).mpr hyx.symm)
        (by simp)
    have hdel : IsVertexDecomposable ((⊤ : SimpleGraph V).induce ({x}ᶜ : Set V)) := by
      have htop : (⊤ : SimpleGraph V).induce ({x}ᶜ : Set V) = ⊤ := by
        ext ⟨a, ha⟩ ⟨b, hb⟩; simp
      rw [htop]
      have hcard : Nat.card ↥({x}ᶜ : Set V) = n + 1 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_compl_set]
        have h1 : Fintype.card ↥({x} : Set V) = 1 := by simp
        simp [Nat.card_eq_fintype_card] at hn
        omega
      exact isVertexDecomposable_top_of_finite (n + 1) hcard
    have hlink : IsVertexDecomposable ((⊤ : SimpleGraph V).induce
        ((⊤ : SimpleGraph V).closedNeighborSet x)ᶜ) := by
      have hbot : (⊤ : SimpleGraph V).induce ((⊤ : SimpleGraph V).closedNeighborSet x)ᶜ = ⊥ := by
        ext ⟨a, ha⟩ ⟨b, hb⟩
        simp at ha
      rw [hbot]; exact .of_bot
    exact .of_shedding x hshed hdel hlink

/-- Every finite complete graph `(⊤ : SimpleGraph V)` is vertex decomposable. -/
theorem isVertexDecomposable_top {V : Type u} [Finite V] :
    IsVertexDecomposable (⊤ : SimpleGraph V) :=
  isVertexDecomposable_top_of_finite (Nat.card V) rfl

private lemma shedding_induce_compl_closedNeighborSet {G : SimpleGraph V} {x y : V}
    (hy : IsSheddingVertex G y) (hxy : x ≠ y) (hnadj : ¬ G.Adj x y) :
    IsSheddingVertex (G.induce (G.closedNeighborSet x)ᶜ)
      ⟨y, fun h ↦ h.elim hxy.symm (fun h' ↦ hnadj h')⟩ := by
  intro S hSsub hSind hmax
  let y₀ : ↥(G.closedNeighborSet x)ᶜ :=
    ⟨y, fun h ↦ h.elim hxy.symm (fun h' ↦ hnadj h')⟩
  let S₀ : Set V := Subtype.val '' S
  have hS₀_sub_nx : S₀ ⊆ (G.closedNeighborSet x)ᶜ := fun _ ⟨a, _, ha⟩ ↦ ha ▸ a.2
  have hS₀_sub_ny : S₀ ⊆ (G.closedNeighborSet y)ᶜ := by
    rintro v ⟨a, haS, rfl⟩ hmem
    apply hSsub haS
    rcases hmem with rfl | hya
    · exact Or.inl rfl
    · exact Or.inr hya
  have hS₀_ind : G.IsIndepSet S₀ := isIndepSet_induce_iff.mp hSind
  have hT_sub_ny : insert x S₀ ⊆ (G.closedNeighborSet y)ᶜ := by
    rintro v (rfl | hv)
    · exact fun h ↦ h.elim hxy (fun h' ↦ hnadj h'.symm)
    · exact hS₀_sub_ny hv
  have hT_ind : G.IsIndepSet (insert x S₀) :=
    isIndepSet_insert hS₀_ind fun u hu hxu ↦ hS₀_sub_nx hu (Or.inr hxu)
  obtain ⟨w, hwy, hwT, hno⟩ := isSheddingVertex_iff.mp hy (insert x S₀) hT_sub_ny hT_ind
  have hwx : w ≠ x := fun h ↦ hwT (h ▸ Set.mem_insert x S₀)
  have hwx_adj : ¬ G.Adj x w := hno x (Set.mem_insert x S₀)
  have hw_in_nx : w ∈ (G.closedNeighborSet x)ᶜ := fun h ↦ h.elim hwx hwx_adj
  let w₀ : ↥(G.closedNeighborSet x)ᶜ := ⟨w, hw_in_nx⟩
  have hw₀_ne : w₀ ≠ y₀ := fun h ↦ hwy (congrArg Subtype.val h)
  have hw₀_notS : w₀ ∉ S := fun h ↦ hwT (Set.mem_insert_of_mem x ⟨w₀, h, rfl⟩)
  have hy₀_notS : y₀ ∉ S := fun h ↦
    hSsub h ((G.induce (G.closedNeighborSet x)ᶜ).self_mem_closedNeighborSet _)
  obtain ⟨u₀, hu₀S, hu₀w⟩ :=
    ((maximal_isIndepSet_induce_compl_singleton_iff hy₀_notS).mp hmax).2 w₀ hw₀_ne hw₀_notS
  exact hno u₀.1 (Set.mem_insert_of_mem x ⟨u₀, hu₀S, rfl⟩) hu₀w

private def isoDoubleLinkCompl {V₁ : Type u} (G₁ : SimpleGraph V₁) (x y : V₁)
    (hxy : x ≠ y) (hadj : G₁.Adj x y) :
    ((G₁.induce ({y}ᶜ : Set V₁)).induce
        ((G₁.induce ({y}ᶜ : Set V₁)).closedNeighborSet ⟨x, hxy⟩)ᶜ) ≃g
      (G₁.induce (G₁.closedNeighborSet x)ᶜ) where
  toEquiv :=
    { toFun := fun z ↦ ⟨z.1.1, by
        have hz := z.2
        simp only [Set.mem_compl_iff, SimpleGraph.mem_closedNeighborSet,
          SimpleGraph.induce_adj, not_or] at hz
        rintro (hzx | hxz)
        · exact hz.1 (Subtype.ext hzx)
        · exact hz.2 hxz⟩
      invFun := fun z ↦ ⟨⟨z.1, fun h ↦ z.2 (Or.inr (h ▸ hadj))⟩, by
        have hz := z.2
        simp only [Set.mem_compl_iff, SimpleGraph.mem_closedNeighborSet,
          SimpleGraph.induce_adj, not_or]
        exact ⟨fun h ↦ hz (Or.inl (congrArg Subtype.val h)), fun h ↦ hz (Or.inr h)⟩⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  map_rel_iff' := Iff.rfl

private def isoDelLink {V₁ : Type u} (G₁ : SimpleGraph V₁) (x y : V₁)
    (hxy : x ≠ y) (hy₀ : y ∈ (G₁.closedNeighborSet x)ᶜ) :
    ((G₁.induce ({y}ᶜ : Set V₁)).induce
        ((G₁.induce ({y}ᶜ : Set V₁)).closedNeighborSet ⟨x, hxy⟩)ᶜ) ≃g
      ((G₁.induce (G₁.closedNeighborSet x)ᶜ).induce ({⟨y, hy₀⟩}ᶜ)) where
  toEquiv :=
    { toFun := fun z ↦ ⟨⟨z.1.1, by
        have hz := z.2
        simp only [Set.mem_compl_iff, SimpleGraph.mem_closedNeighborSet,
          SimpleGraph.induce_adj, not_or] at hz
        rintro (hzx | hxz)
        · exact hz.1 (Subtype.ext hzx)
        · exact hz.2 hxz⟩, fun h ↦ z.1.2 (congrArg Subtype.val h)⟩
      invFun := fun z ↦ ⟨⟨z.1.1, fun h ↦ z.2 (Subtype.ext h)⟩, by
        have hz := z.1.2
        simp only [Set.mem_compl_iff, SimpleGraph.mem_closedNeighborSet, not_or] at hz
        simp only [Set.mem_compl_iff, SimpleGraph.mem_closedNeighborSet,
          SimpleGraph.induce_adj, not_or]
        exact ⟨fun h ↦ hz.1 (congrArg Subtype.val h), fun h ↦ hz.2 h⟩⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
  map_rel_iff' := Iff.rfl

private def isoLinkComm {V₁ : Type u} (G₁ : SimpleGraph V₁) (x y : V₁)
    (hx₀ : x ∈ (G₁.closedNeighborSet y)ᶜ) (hy₀ : y ∈ (G₁.closedNeighborSet x)ᶜ) :
    ((G₁.induce (G₁.closedNeighborSet y)ᶜ).induce
        ((G₁.induce (G₁.closedNeighborSet y)ᶜ).closedNeighborSet ⟨x, hx₀⟩)ᶜ) ≃g
      ((G₁.induce (G₁.closedNeighborSet x)ᶜ).induce
        ((G₁.induce (G₁.closedNeighborSet x)ᶜ).closedNeighborSet ⟨y, hy₀⟩)ᶜ) where
  toEquiv :=
    { toFun := fun z ↦ ⟨⟨z.1.1, by
        have hz := z.2
        simp only [Set.mem_compl_iff, SimpleGraph.mem_closedNeighborSet,
          SimpleGraph.induce_adj, not_or] at hz
        rintro (hzx | hxz)
        · exact hz.1 (Subtype.ext hzx)
        · exact hz.2 hxz⟩, by
        have hz1 := z.1.2
        simp only [Set.mem_compl_iff, SimpleGraph.mem_closedNeighborSet, not_or] at hz1
        simp only [Set.mem_compl_iff, SimpleGraph.mem_closedNeighborSet,
          SimpleGraph.induce_adj, not_or]
        exact ⟨fun h ↦ hz1.1 (congrArg Subtype.val h), fun h ↦ hz1.2 h⟩⟩
      invFun := fun z ↦ ⟨⟨z.1.1, by
        have hz := z.2
        simp only [Set.mem_compl_iff, SimpleGraph.mem_closedNeighborSet,
          SimpleGraph.induce_adj, not_or] at hz
        rintro (hzy | hyz)
        · exact hz.1 (Subtype.ext hzy)
        · exact hz.2 hyz⟩, by
        have hz1 := z.1.2
        simp only [Set.mem_compl_iff, SimpleGraph.mem_closedNeighborSet, not_or] at hz1
        simp only [Set.mem_compl_iff, SimpleGraph.mem_closedNeighborSet,
          SimpleGraph.induce_adj, not_or]
        exact ⟨fun h ↦ hz1.1 (congrArg Subtype.val h), fun h ↦ hz1.2 h⟩⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
  map_rel_iff' := Iff.rfl

/-- **Link hereditariness of vertex decomposability**: if `G` is vertex decomposable, then for
every vertex `x`, the link `G \ N_G[x]` (`G.induce (G.closedNeighborSet x)ᶜ`) is vertex
decomposable. -/
theorem IsVertexDecomposable.induce_compl_closedNeighborSet {V' : Type u} {G : SimpleGraph V'}
    (hG : IsVertexDecomposable G) (x : V') :
    IsVertexDecomposable (G.induce (G.closedNeighborSet x)ᶜ) := by
  induction hG with
  | of_bot =>
    have hbot : (⊥ : SimpleGraph _).induce ((⊥ : SimpleGraph _).closedNeighborSet x)ᶜ = ⊥ := by
      ext a b; simp
    rw [hbot]; exact .of_bot
  | @of_shedding V₁ G₁ y hy hdel hlink ihdel ihlink =>
    by_cases hxy : x = y
    · subst hxy; exact hlink
    · by_cases hadj : G₁.Adj x y
      · exact Iso.isVertexDecomposable (ihdel ⟨x, hxy⟩) (isoDoubleLinkCompl G₁ x y hxy hadj)
      · have hy_mem : y ∈ (G₁.closedNeighborSet x)ᶜ :=
          fun h ↦ h.elim (fun h' ↦ hxy h'.symm) (fun h' ↦ hadj h')
        let y₀ : ↥(G₁.closedNeighborSet x)ᶜ := ⟨y, hy_mem⟩
        have hshed' : IsSheddingVertex (G₁.induce (G₁.closedNeighborSet x)ᶜ) y₀ :=
          shedding_induce_compl_closedNeighborSet hy hxy hadj
        have hdel' : IsVertexDecomposable
            ((G₁.induce (G₁.closedNeighborSet x)ᶜ).induce ({y₀}ᶜ)) :=
          Iso.isVertexDecomposable (ihdel ⟨x, hxy⟩) (isoDelLink G₁ x y hxy hy_mem)
        have hx_link : x ∈ (G₁.closedNeighborSet y)ᶜ :=
          fun h ↦ h.elim hxy (fun h' ↦ hadj h'.symm)
        have hlink' : IsVertexDecomposable
            ((G₁.induce (G₁.closedNeighborSet x)ᶜ).induce
              ((G₁.induce (G₁.closedNeighborSet x)ᶜ).closedNeighborSet y₀)ᶜ) :=
          Iso.isVertexDecomposable (ihlink ⟨x, hx_link⟩) (isoLinkComm G₁ x y hx_link hy_mem)
        exact .of_shedding y₀ hshed' hdel' hlink'

end VertexDecomposability

/-! ### 3. Nonpure Graph Shellings and Shellability -/

section Shellability

universe u v
variable {V : Type u} {W : Type v}

/-- A sequence `F : Fin m → Set V` is a **graph shelling** (nonpure shelling of the independence
complex $\Delta_G$) if:
1. every `F i` is a maximal independent set of `G`,
2. `F` is injective,
3. every maximal independent set of `G` appears in `Set.range F`, and
4. for all `i < j`, there exist `v ∈ F j \ F i` and `l < j` with `F j \ F l = {v}`. -/
@[expose]
def IsGraphShelling (G : SimpleGraph V) {m : ℕ} (F : Fin m → Set V) : Prop :=
  (∀ i : Fin m, Maximal G.IsIndepSet (F i)) ∧
  Function.Injective F ∧
  (∀ A : Set V, Maximal G.IsIndepSet A → ∃ i : Fin m, F i = A) ∧
  ∀ ⦃i j : Fin m⦄, i < j →
    ∃ v ∈ F j \ F i, ∃ l : Fin m, l < j ∧ F j \ F l = {v}

/-- A simple graph `G` is **shellable** (`IsShellableGraph G`) if its independence complex
$\Delta_G$ admits a shelling order `F : Fin m → Set V` (in the nonpure Björner–Wachs sense). -/
@[expose]
def IsShellableGraph (G : SimpleGraph V) : Prop :=
  ∃ (m : ℕ) (F : Fin m → Set V), IsGraphShelling G F

lemma isShellableGraph_def (G : SimpleGraph V) :
    IsShellableGraph G = ∃ (m : ℕ) (F : Fin m → Set V), IsGraphShelling G F := rfl

@[simp, grind =]
lemma isShellableGraph_iff {G : SimpleGraph V} :
    IsShellableGraph G ↔ ∃ (m : ℕ) (F : Fin m → Set V), IsGraphShelling G F := Iff.rfl

/-- A graph isomorphism transports a nonpure shelling `IsGraphShelling G F` to `H`. -/
theorem Iso.isGraphShelling {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {m : ℕ} {F : Fin m → Set V} (hF : IsGraphShelling G F) :
    IsGraphShelling H (fun i ↦ e '' F i) := by
  refine ⟨fun i ↦ maximal_isIndepSet_image_iso e (hF.1 i), ?_, ?_, ?_⟩
  · intro i j hij
    exact hF.2.1 (Set.image_injective.mpr e.injective hij)
  · intro A hA
    obtain ⟨i, hi⟩ := hF.2.2.1 (e.symm '' A) (maximal_isIndepSet_image_iso e.symm hA)
    refine ⟨i, ?_⟩
    dsimp only
    rw [hi, Set.image_image]
    simp [e.apply_symm_apply]
  · intro i j hij
    obtain ⟨v, ⟨hvFj, hvFi⟩, l, hlj, hdiff⟩ := hF.2.2.2 hij
    refine ⟨e v, ⟨⟨v, hvFj, rfl⟩, fun ⟨u, huFi, hue⟩ ↦ hvFi (e.injective hue ▸ huFi)⟩, l, hlj, ?_⟩
    dsimp only
    rw [← Set.image_sdiff e.injective, hdiff, Set.image_singleton]

theorem Iso.isShellableGraph_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsShellableGraph G ↔ IsShellableGraph H :=
  ⟨fun ⟨_, _, hF⟩ ↦ ⟨_, _, Iso.isGraphShelling e hF⟩,
   fun ⟨_, _, hF⟩ ↦ ⟨_, _, Iso.isGraphShelling e.symm hF⟩⟩

/-- The edgeless graph `(⊥ : SimpleGraph V)` is shellable. -/
theorem isShellableGraph_bot (V : Type*) : IsShellableGraph (⊥ : SimpleGraph V) := by
  refine ⟨1, fun _ ↦ Set.univ, fun _ ↦ ?_, fun _ _ _ ↦ Subsingleton.elim _ _, ?_, ?_⟩
  · exact ⟨fun _ _ _ _ h hadj ↦ hadj, fun _ _ _ ↦ Set.subset_univ _⟩
  · intro A hA
    refine ⟨0, (Set.eq_univ_iff_forall.mpr fun v ↦
      hA.2 (fun _ _ _ _ h hadj ↦ hadj) (Set.subset_univ A) (Set.mem_univ v)).symm⟩
  · intro i j hij
    exact absurd hij (by rw [Subsingleton.elim i j]; exact lt_irrefl _)

/-- Every finite complete graph `(⊤ : SimpleGraph V)` is shellable. -/
theorem isShellableGraph_top {V : Type*} [Finite V] :
    IsShellableGraph (⊤ : SimpleGraph V) := by
  classical
  rcases isEmpty_or_nonempty V with hEmpty | hNonempty
  · have hbot : (⊤ : SimpleGraph V) = ⊥ := Subsingleton.elim _ _
    rw [hbot]; exact isShellableGraph_bot V
  · let e : Fin (Nat.card V) ≃ V := (Finite.equivFin V).symm
    refine ⟨Nat.card V, fun i ↦ {e i}, fun i ↦ ?_, ?_, ?_, ?_⟩
    · rw [SimpleGraph.maximal_isIndepSet_iff_forall_exists_adj]
      refine ⟨isIndepSet_singleton _ _, fun w hw ↦ ?_⟩
      exact ⟨e i, Set.mem_singleton _, (SimpleGraph.top_adj _ _).mpr (Ne.symm hw)⟩
    · intro i j hij
      exact e.injective (Set.singleton_eq_singleton_iff.mp hij)
    · intro A hA
      rw [SimpleGraph.maximal_isIndepSet_iff_forall_exists_adj] at hA
      obtain ⟨v₀⟩ := hNonempty
      have hne : A.Nonempty := by
        by_contra! hemp
        rw [hemp] at hA
        obtain ⟨u, hu, _⟩ := hA.2 v₀ (Set.notMem_empty v₀)
        exact hu
      obtain ⟨a, ha⟩ := hne
      have hsing : A = {a} := Set.Subset.antisymm (fun b hb ↦ by
        by_contra hba
        have hab : a ≠ b := fun h ↦ hba (Set.mem_singleton_iff.mpr h.symm)
        exact hA.1 ha hb hab ((SimpleGraph.top_adj a b).mpr hab))
        (Set.singleton_subset_iff.mpr ha)
      refine ⟨e.symm a, ?_⟩
      dsimp only
      rw [e.apply_symm_apply, hsing]
    · intro i j hij
      have hne : e j ≠ e i := fun h ↦ hij.ne (e.injective h).symm
      have hdiff : ({e j} : Set V) \ ({e i} : Set V) = {e j} := by
        ext x; simp only [Set.mem_sdiff, Set.mem_singleton_iff]; exact ⟨fun h ↦ h.1,
          fun h ↦ ⟨h, fun h' ↦ hne (h.symm.trans h')⟩⟩
      refine ⟨e j, by rw [hdiff]; exact Set.mem_singleton _, i, hij, hdiff⟩

/-- Subsequence extraction lemma for nonpure shellings: restricting indices `i : Fin m`
to those satisfying `P i` yields a strictly monotone embedding `Fin k ↪ Fin m`. -/
private lemma extract_subsequence {m : ℕ} (P : Fin m → Prop) :
    ∃ (k : ℕ) (ι : Fin k ↪ Fin m),
      StrictMono ι ∧ ∀ i : Fin m, P i ↔ ∃ a : Fin k, ι a = i := by
  classical
  let s : Finset (Fin m) := Finset.univ.filter P
  refine ⟨s.card, (s.orderEmbOfFin rfl).toEmbedding, (s.orderEmbOfFin rfl).strictMono,
    fun i ↦ ?_⟩
  constructor
  · intro hi
    have his : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    refine ⟨(s.orderIsoOfFin rfl).symm ⟨i, his⟩, ?_⟩
    exact (s.orderIsoOfFin rfl).apply_symm_apply ⟨i, his⟩ |> congrArg Subtype.val
  · rintro ⟨a, rfl⟩
    exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem s rfl a)).2

/-- **Link hereditariness of nonpure shellability**: if `G` is shellable, then for every vertex
`x : V`, the link `G \ N_G[x]` is shellable. -/
theorem IsShellableGraph.induce_compl_closedNeighborSet {V : Type u} {G : SimpleGraph V}
    (hG : IsShellableGraph G) (x : V) :
    IsShellableGraph (G.induce (G.closedNeighborSet x)ᶜ) := by
  classical
  obtain ⟨m, F, hFacet, hInj, hSurj, hExch⟩ := hG
  let P : Fin m → Prop := fun i ↦ x ∈ F i
  obtain ⟨k, ι, hι_mono, hι_range⟩ := extract_subsequence P
  let val : ↥(G.closedNeighborSet x)ᶜ → V := Subtype.val
  let F' : Fin k → Set ↥(G.closedNeighborSet x)ᶜ := fun a ↦ val ⁻¹' (F (ι a))
  have hsub_nx : ∀ a : Fin k, F (ι a) \ {x} ⊆ (G.closedNeighborSet x)ᶜ := by
    intro a u ⟨huF, hux⟩ huN
    rcases huN with rfl | hxu
    · exact hux rfl
    · exact (hFacet (ι a)).prop ((hι_range (ι a)).mpr ⟨a, rfl⟩) huF (Ne.symm hux) hxu
  have himg : ∀ a : Fin k, val '' (F' a) = F (ι a) \ {x} := by
    intro a
    ext u
    simp only [F', val, Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨fun ⟨v, hvF, hvu⟩ ↦ ⟨hvu ▸ hvF, fun hux ↦ v.2 (Or.inl (hvu.trans hux))⟩,
      fun ⟨huF, hux⟩ ↦ ⟨⟨u, hsub_nx a ⟨huF, hux⟩⟩, huF, rfl⟩⟩
  refine ⟨k, F', fun a ↦ ?_, fun a b hab ↦ ?_, fun A hA ↦ ?_, fun a b hab ↦ ?_⟩
  · rw [maximal_isIndepSet_induce_iff, himg a]
    refine ⟨(hFacet (ι a)).prop.mono Set.sdiff_subset, fun w hwN hwDiff ↦ ?_⟩
    have hwF : w ∉ F (ι a) := fun h ↦ hwDiff ⟨h, fun hwx ↦ hwN (Or.inl hwx)⟩
    obtain ⟨u, huF, huw⟩ :=
      (SimpleGraph.maximal_isIndepSet_iff_forall_exists_adj.mp (hFacet (ι a))).2 w hwF
    have hux : u ≠ x := fun h ↦ hwN (Or.inr (h ▸ huw))
    exact ⟨u, ⟨huF, hux⟩, huw⟩
  · apply hι_mono.injective
    apply hInj
    have hEqImg : val '' F' a = val '' F' b := congrArg (val '' ·) hab
    rw [himg a, himg b] at hEqImg
    have hxa : x ∈ F (ι a) := (hι_range (ι a)).mpr ⟨a, rfl⟩
    have hxb : x ∈ F (ι b) := (hι_range (ι b)).mpr ⟨b, rfl⟩
    ext u
    by_cases hux : u = x
    · subst hux; exact iff_of_true hxa hxb
    · have := congrArg (u ∈ ·) hEqImg
      simpa [hux] using this
  · let A' : Set V := insert x (val '' A)
    have hA'max : Maximal G.IsIndepSet A' := by
      rw [SimpleGraph.maximal_isIndepSet_iff_forall_exists_adj]
      obtain ⟨hAind, hAdom⟩ := maximal_isIndepSet_induce_iff.mp hA
      refine ⟨isIndepSet_insert hAind fun w ⟨v, _, hv⟩ hxw ↦
        v.2 (Or.inr (by simpa [val, hv] using hxw)), fun w hwA' ↦ ?_⟩
      by_cases hwN : w ∈ G.closedNeighborSet x
      · rcases hwN with rfl | hxw
        · exact False.elim (hwA' (Set.mem_insert _ _))
        · exact ⟨x, Set.mem_insert x _, hxw⟩
      · have hwImg : w ∉ val '' A := fun h ↦ hwA' (Set.mem_insert_of_mem x h)
        obtain ⟨u, huImg, huw⟩ := hAdom w hwN hwImg
        exact ⟨u, Set.mem_insert_of_mem x huImg, huw⟩
    obtain ⟨i, hi⟩ := hSurj A' hA'max
    have hiP : P i := by change x ∈ F i; rw [hi]; exact Set.mem_insert x _
    obtain ⟨a, ha⟩ := (hι_range i).mp hiP
    refine ⟨a, ?_⟩
    apply Set.image_injective.mpr Subtype.val_injective
    rw [himg a, ha, hi]
    ext u
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | ⟨v, hvA, rfl⟩, hux⟩
      · exact (hux rfl).elim
      · exact ⟨v, hvA, rfl⟩
    · rintro ⟨v, hvA, rfl⟩
      exact ⟨Or.inr ⟨v, hvA, rfl⟩, fun h ↦ v.2 (Or.inl h)⟩
  · obtain ⟨v, ⟨hvFb, hvFa⟩, l, hl, hdiff⟩ := hExch (hι_mono hab)
    have hxb : x ∈ F (ι b) := (hι_range (ι b)).mpr ⟨b, rfl⟩
    have hxa : x ∈ F (ι a) := (hι_range (ι a)).mpr ⟨a, rfl⟩
    have hvx : v ≠ x := fun h ↦ hvFa (h ▸ hxa)
    have hxl : x ∈ F l := by
      by_contra hxnl
      have hx_diff : x ∈ F (ι b) \ F l := ⟨hxb, hxnl⟩
      rw [hdiff, Set.mem_singleton_iff] at hx_diff
      exact hvx hx_diff.symm
    obtain ⟨c, rfl⟩ := (hι_range l).mp hxl
    have hcb : c < b := hι_mono.lt_iff_lt.mp hl
    have hvN : v ∈ (G.closedNeighborSet x)ᶜ := hsub_nx b ⟨hvFb, hvx⟩
    let v₀ : ↥(G.closedNeighborSet x)ᶜ := ⟨v, hvN⟩
    have hvFa' : v₀ ∉ F' a := fun h ↦ hvFa h
    refine ⟨v₀, ⟨hvFb, hvFa'⟩, c, hcb, ?_⟩
    apply Set.image_injective.mpr Subtype.val_injective
    rw [Set.image_sdiff Subtype.val_injective, himg b, himg c, Set.image_singleton]
    ext u
    simp only [Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨huFb, hux⟩, hunc⟩
      have huFl : u ∉ F (ι c) := fun h ↦ hunc ⟨h, hux⟩
      have := hdiff ▸ (Set.mem_sdiff u).mpr ⟨huFb, huFl⟩
      exact this
    · rintro rfl
      have hu : v₀.1 ∈ ({v₀.1} : Set V) := Set.mem_singleton _
      rw [← hdiff] at hu
      exact ⟨⟨hu.1, hvx⟩, fun h ↦ hu.2 h.1⟩

/-- Helper lemma: concatenating a shelling of `G \ x` with `insert x` applied to a shelling of
`G \ N_G[x]` produces a shelling of `G` whenever `x` is a shedding vertex of `G`. -/
private lemma isGraphShelling_of_isVertexDecomposable_step {V : Type u} {G : SimpleGraph V}
    (x : V) (hx : IsSheddingVertex G x)
    {m₁ m₂ : ℕ}
    {F₁ : Fin m₁ → Set ↥({x}ᶜ : Set V)} (hF₁ : IsGraphShelling (G.induce ({x}ᶜ : Set V)) F₁)
    {F₂ : Fin m₂ → Set ↥(G.closedNeighborSet x)ᶜ}
    (hF₂ : IsGraphShelling (G.induce (G.closedNeighborSet x)ᶜ) F₂) :
    ∃ (m : ℕ) (F : Fin m → Set V), IsGraphShelling G F := by
  classical
  let val₁ : ↥({x}ᶜ : Set V) → V := Subtype.val
  let val₂ : ↥(G.closedNeighborSet x)ᶜ → V := Subtype.val
  let G₁ : Fin m₁ → Set V := fun i ↦ val₁ '' F₁ i
  let G₂ : Fin m₂ → Set V := fun j ↦ insert x (val₂ '' F₂ j)
  let F : Fin (m₁ + m₂) → Set V := Fin.append G₁ G₂
  have hG₁_max : ∀ i : Fin m₁, Maximal G.IsIndepSet (G₁ i) := by
    intro i
    have hxi : x ∉ G₁ i := fun ⟨u, _, hu⟩ ↦ u.2 (Set.mem_singleton_iff.mpr hu)
    have hpre : ((Subtype.val : ↥({x}ᶜ : Set V) → V) ⁻¹' G₁ i) = F₁ i :=
      Set.preimage_image_eq _ Subtype.val_injective
    rcases maximal_isIndepSet_induce_compl_singleton_cases hxi (hpre ▸ hF₁.1 i) with
      hmax | hmax_ins
    · exact hmax
    · exfalso
      have hSsub : G₁ i ⊆ (G.closedNeighborSet x)ᶜ := by
        rintro u ⟨a, haF, rfl⟩ hmem
        rcases hmem with hax | hxa
        · exact a.2 (Set.mem_singleton_iff.mpr hax)
        · exact hmax_ins.prop (Set.mem_insert x _) (Set.mem_insert_of_mem x ⟨a, haF, rfl⟩)
            (G.ne_of_adj hxa) hxa
      exact hx (G₁ i) hSsub (hmax_ins.prop.mono (Set.subset_insert x _)) (hpre ▸ hF₁.1 i)
  have hG₂_max : ∀ j : Fin m₂, Maximal G.IsIndepSet (G₂ j) := by
    intro j
    obtain ⟨hFj_ind, hFj_dom⟩ := maximal_isIndepSet_induce_iff.mp (hF₂.1 j)
    rw [SimpleGraph.maximal_isIndepSet_iff_forall_exists_adj]
    refine ⟨isIndepSet_insert hFj_ind fun w ⟨v, _, hv⟩ hxw ↦
      v.2 (Or.inr (by simpa [val₂, hv] using hxw)), fun w hw ↦ ?_⟩
    by_cases hwN : w ∈ G.closedNeighborSet x
    · rcases hwN with rfl | hxw
      · exact False.elim (hw (Set.mem_insert _ _))
      · exact ⟨x, Set.mem_insert x _, hxw⟩
    · have hwImg : w ∉ val₂ '' F₂ j := fun h ↦ hw (Set.mem_insert_of_mem x h)
      obtain ⟨u, huImg, huw⟩ := hFj_dom w hwN hwImg
      exact ⟨u, Set.mem_insert_of_mem x huImg, huw⟩
  have hF_max : ∀ k : Fin (m₁ + m₂), Maximal G.IsIndepSet (F k) := by
    intro k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp only [F, Fin.append_left]; exact hG₁_max i
    · simp only [F, Fin.append_right]; exact hG₂_max j
  have hF_inj : Function.Injective F := by
    have hx_G₁ : ∀ i : Fin m₁, x ∉ G₁ i := fun i ⟨u, _, hu⟩ ↦ u.2 (Set.mem_singleton_iff.mpr hu)
    have hx_G₂ : ∀ j : Fin m₂, x ∈ G₂ j := fun j ↦ Set.mem_insert x _
    intro a b hab
    induction a using Fin.addCases with
    | left ia =>
      induction b using Fin.addCases with
      | left ib =>
        simp only [F, Fin.append_left] at hab
        exact congrArg (Fin.castAdd m₂)
          (hF₁.2.1 (Set.image_injective.mpr Subtype.val_injective hab))
      | right jb =>
        simp only [F, Fin.append_left, Fin.append_right] at hab
        exact False.elim (hx_G₁ ia (hab ▸ hx_G₂ jb))
    | right ja =>
      induction b using Fin.addCases with
      | left ib =>
        simp only [F, Fin.append_left, Fin.append_right] at hab
        exact False.elim (hx_G₁ ib (hab.symm ▸ hx_G₂ ja))
      | right jb =>
        simp only [F, Fin.append_right] at hab
        have hx2a : x ∉ val₂ '' F₂ ja := fun ⟨u, _, hu⟩ ↦ u.2 (Or.inl hu)
        have hx2b : x ∉ val₂ '' F₂ jb := fun ⟨u, _, hu⟩ ↦ u.2 (Or.inl hu)
        have himg_eq : val₂ '' F₂ ja = val₂ '' F₂ jb := by
          ext u
          by_cases hux : u = x
          · subst hux; exact iff_of_false hx2a hx2b
          · have := congrArg (u ∈ ·) hab
            simpa [G₂, hux] using this
        exact congrArg (Fin.natAdd m₁)
          (hF₂.2.1 (Set.image_injective.mpr Subtype.val_injective himg_eq))
  have hF_surj : ∀ A : Set V, Maximal G.IsIndepSet A → ∃ k : Fin (m₁ + m₂), F k = A := by
    intro A hA
    by_cases hxA : x ∈ A
    · let A' : Set ↥(G.closedNeighborSet x)ᶜ := val₂ ⁻¹' A
      have hA_nx : A \ {x} ⊆ (G.closedNeighborSet x)ᶜ := by
        intro u ⟨huA, hux⟩ huN
        rcases huN with rfl | hxu
        · exact hux rfl
        · exact hA.prop hxA huA (Ne.symm hux) hxu
      have hA'_img : val₂ '' A' = A \ {x} := by
        ext u
        simp only [A', val₂, Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨fun ⟨v, hvA, hvu⟩ ↦ ⟨hvu ▸ hvA, fun hux ↦ v.2 (Or.inl (hvu.trans hux))⟩,
          fun ⟨huA, hux⟩ ↦ ⟨⟨u, hA_nx ⟨huA, hux⟩⟩, huA, rfl⟩⟩
      have hA'_max : Maximal (G.induce (G.closedNeighborSet x)ᶜ).IsIndepSet A' := by
        rw [maximal_isIndepSet_induce_iff, hA'_img]
        refine ⟨hA.prop.mono Set.sdiff_subset, fun w hwN hwDiff ↦ ?_⟩
        have hwA : w ∉ A := fun h ↦ hwDiff ⟨h, fun hwx ↦ hwN (Or.inl hwx)⟩
        obtain ⟨u, huA, huw⟩ :=
          (SimpleGraph.maximal_isIndepSet_iff_forall_exists_adj.mp hA).2 w hwA
        have hux : u ≠ x := fun h ↦ hwN (Or.inr (h ▸ huw))
        exact ⟨u, ⟨huA, hux⟩, huw⟩
      obtain ⟨j, hj⟩ := hF₂.2.2.1 A' hA'_max
      refine ⟨Fin.natAdd m₁ j, ?_⟩
      simp only [F, Fin.append_right, G₂, hj, hA'_img]
      ext u
      simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.elim (fun h ↦ h ▸ hxA) (fun h ↦ h.1),
        fun huA ↦ by_cases (fun hux : u = x ↦ Or.inl hux) (fun hux ↦ Or.inr ⟨huA, hux⟩)⟩
    · let A' : Set ↥({x}ᶜ : Set V) := val₁ ⁻¹' A
      have hA'_img : val₁ '' A' = A := by
        rw [Set.image_preimage_eq_iff, Subtype.range_coe]
        intro u huA heq
        exact hxA (heq ▸ huA)
      have hA'_max : Maximal (G.induce ({x}ᶜ : Set V)).IsIndepSet A' := by
        rw [maximal_isIndepSet_induce_iff, hA'_img]
        refine ⟨hA.prop, fun w hw hwA ↦ ?_⟩
        exact (SimpleGraph.maximal_isIndepSet_iff_forall_exists_adj.mp hA).2 w hwA
      obtain ⟨i, hi⟩ := hF₁.2.2.1 A' hA'_max
      refine ⟨Fin.castAdd m₂ i, ?_⟩
      simp only [F, Fin.append_left, G₁, hi, hA'_img]
  have hF_exch : ∀ ⦃a b : Fin (m₁ + m₂)⦄, a < b →
      ∃ v ∈ F b \ F a, ∃ l : Fin (m₁ + m₂), l < b ∧ F b \ F l = {v} := by
    intro a b hab
    induction b using Fin.addCases with
    | left ib =>
      have ha_lt : a.val < m₁ := lt_trans (Fin.lt_def.mp hab) ib.isLt
      let ia : Fin m₁ := ⟨a.val, ha_lt⟩
      have ha_eq : a = Fin.castAdd m₂ ia := Fin.ext rfl
      rw [ha_eq]
      have hib : ia < ib := Fin.lt_def.mpr (Fin.lt_def.mp hab)
      obtain ⟨v, ⟨hvFb, hvFa⟩, l, hlb, hdiff⟩ := hF₁.2.2.2 hib
      refine ⟨v.1, ?_, Fin.castAdd m₂ l, Fin.lt_def.mpr hlb, ?_⟩
      · simp only [F, Fin.append_left, G₁]
        exact ⟨⟨v, hvFb, rfl⟩, fun ⟨u, huFa, hue⟩ ↦ hvFa (Subtype.ext hue ▸ huFa)⟩
      · simp only [F, Fin.append_left, G₁]
        rw [← Set.image_sdiff Subtype.val_injective, hdiff, Set.image_singleton]
    | right jb =>
      induction a using Fin.addCases with
      | left ia =>
        let A₀ : Set V := val₂ '' F₂ jb
        have hA₀_sub_nx : A₀ ⊆ (G.closedNeighborSet x)ᶜ := fun _ ⟨a, _, ha⟩ ↦ ha ▸ a.2
        have hA₀_sub_x : A₀ ⊆ ({x}ᶜ : Set V) := fun u hu heq ↦ hA₀_sub_nx hu (Or.inl heq)
        have hA₀_ind : G.IsIndepSet A₀ := (isIndepSet_induce_iff).mp (hF₂.1 jb).prop
        obtain ⟨M', hA₀M', hM'max⟩ := exists_maximal_indepSet_superset
          (U := ({x}ᶜ : Set V)) (isIndepSet_induce_preimage hA₀_ind)
        obtain ⟨l, hl⟩ := hF₁.2.2.1 M' hM'max
        have hA₀M : A₀ ⊆ G₁ l := by
          intro u huA₀
          obtain ⟨v, hvF₂, rfl⟩ := huA₀
          have hu' : (⟨v.1, hA₀_sub_x ⟨v, hvF₂, rfl⟩⟩ : ↥({x}ᶜ : Set V)) ∈ M' :=
            hA₀M' ⟨v, hvF₂, rfl⟩
          rw [← hl] at hu'
          exact ⟨⟨v.1, hA₀_sub_x ⟨v, hvF₂, rfl⟩⟩, hu', rfl⟩
        have hxl : x ∉ G₁ l := fun ⟨u, _, hu⟩ ↦ u.2 (Set.mem_singleton_iff.mpr hu)
        have hx_ia : x ∉ G₁ ia := fun ⟨u, _, hu⟩ ↦ u.2 (Set.mem_singleton_iff.mpr hu)
        refine ⟨x, ?_, Fin.castAdd m₂ l, ?_, ?_⟩
        · simp only [F, Fin.append_right, Fin.append_left, G₂]
          exact ⟨Set.mem_insert x _, hx_ia⟩
        · exact Fin.lt_def.mpr (by simp; omega)
        · simp only [F, Fin.append_right, Fin.append_left, G₂]
          ext u
          simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | huA₀, huGl⟩
            · rfl
            · exact False.elim (huGl (hA₀M huA₀))
          · rintro rfl
            exact ⟨Or.inl rfl, hxl⟩
      | right ja =>
        have hja_lt : ja < jb := Fin.lt_def.mpr (by
          have := Fin.lt_def.mp hab; simp only [Fin.val_natAdd] at this; omega)
        obtain ⟨v, ⟨hvFb, hvFa⟩, l, hlb, hdiff⟩ := hF₂.2.2.2 hja_lt
        have hvx : v.1 ≠ x := fun h ↦ v.2 (Or.inl h)
        refine ⟨v.1, ?_, Fin.natAdd m₁ l, Fin.lt_def.mpr (by simp [hlb]), ?_⟩
        · simp only [F, Fin.append_right, G₂, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_image,
            not_or]
          exact ⟨Or.inr ⟨v, hvFb, rfl⟩, hvx, fun ⟨u, huFa, hue⟩ ↦ hvFa (Subtype.ext hue ▸ huFa)⟩
        · simp only [F, Fin.append_right, G₂]
          ext u
          simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_image, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | ⟨w, hwFb, rfl⟩, hnot⟩
            · exact False.elim (hnot (Or.inl rfl))
            · have hwFl : w ∉ F₂ l := fun h ↦ hnot (Or.inr ⟨w, h, rfl⟩)
              have hmem : w ∈ F₂ jb \ F₂ l := ⟨hwFb, hwFl⟩
              rw [hdiff, Set.mem_singleton_iff] at hmem
              exact congrArg Subtype.val hmem
          · rintro rfl
            have hmem : v ∈ ({v} : Set ↥(G.closedNeighborSet x)ᶜ) := Set.mem_singleton _
            rw [← hdiff] at hmem
            refine ⟨Or.inr ⟨v, hmem.1, rfl⟩, ?_⟩
            rintro (hvx' | ⟨w, hwFl, hwv⟩)
            · exact hvx hvx'
            · exact hmem.2 (Subtype.ext hwv ▸ hwFl)
  exact ⟨m₁ + m₂, F, hF_max, hF_inj, hF_surj, hF_exch⟩

/-- **Björner–Wachs / Woodroofe Theorem**: every vertex decomposable graph is shellable (in the
nonpure sense `IsShellableGraph`). -/
theorem IsVertexDecomposable.isShellableGraph {V' : Type u} {G : SimpleGraph V'}
    (hG : IsVertexDecomposable G) : IsShellableGraph G := by
  induction hG with
  | of_bot => exact isShellableGraph_bot _
  | of_shedding x hx _ _ ihdel ihlink =>
    obtain ⟨m₁, F₁, hF₁⟩ := ihdel
    obtain ⟨m₂, F₂, hF₂⟩ := ihlink
    exact isGraphShelling_of_isVertexDecomposable_step x hx hF₁ hF₂

end Shellability

/-! ### 4. Graph Operations: Rooted Product and Family Corona -/

section GraphOperations

universe u v
variable {V : Type u} {W : V → Type v}

/-- The **rooted product** `rootedProd G H root` of a simple graph `G` on `V` by a family of
rooted simple graphs `H x` on `W x` with root vertices `root x : W x` (Godsil–McKay 1978). -/
@[expose]
def rootedProd (G : SimpleGraph V) (H : ∀ x : V, SimpleGraph (W x)) (root : ∀ x : V, W x) :
    SimpleGraph (Σ x : V, W x) where
  Adj a b :=
    (∃ h : a.1 = b.1, (H a.1).Adj a.2 (h.symm ▸ b.2)) ∨
    (G.Adj a.1 b.1 ∧ a.2 = root a.1 ∧ b.2 = root b.1)
  symm := ⟨fun {a b} hab ↦ by
    rcases a with ⟨x, y⟩; rcases b with ⟨x', y'⟩
    rcases hab with ⟨h, hadj⟩ | ⟨hadj, ha, hb⟩
    · dsimp only at h hadj; subst h; exact Or.inl ⟨rfl, hadj.symm⟩
    · exact Or.inr ⟨hadj.symm, hb, ha⟩⟩
  loopless := ⟨fun a ha ↦ by
    rcases ha with ⟨_, hadj⟩ | ⟨hadj, _⟩
    · exact (H a.1).ne_of_adj hadj rfl
    · exact G.ne_of_adj hadj rfl⟩

@[simp, grind =]
lemma rootedProd_adj {G : SimpleGraph V} {H : ∀ x : V, SimpleGraph (W x)} {root : ∀ x : V, W x}
    {a b : Σ x : V, W x} :
    (rootedProd G H root).Adj a b ↔
      (∃ h : a.1 = b.1, (H a.1).Adj a.2 (h.symm ▸ b.2)) ∨
      (G.Adj a.1 b.1 ∧ a.2 = root a.1 ∧ b.2 = root b.1) := Iff.rfl

lemma rootedProd_adj_mk_same {G : SimpleGraph V} {H : ∀ x : V, SimpleGraph (W x)}
    {root : ∀ x : V, W x} {x : V} {y y' : W x} :
    (rootedProd G H root).Adj ⟨x, y⟩ ⟨x, y'⟩ ↔ (H x).Adj y y' :=
  ⟨fun h ↦ h.elim (fun ⟨_, hadj⟩ ↦ hadj) (fun ⟨hG, _⟩ ↦ False.elim (G.ne_of_adj hG rfl)),
   fun h ↦ Or.inl ⟨rfl, h⟩⟩

lemma rootedProd_adj_mk_ne {G : SimpleGraph V} {H : ∀ x : V, SimpleGraph (W x)}
    {root : ∀ x : V, W x} {x x' : V} (hx : x ≠ x') {y : W x} {y' : W x'} :
    (rootedProd G H root).Adj ⟨x, y⟩ ⟨x', y'⟩ ↔
      G.Adj x x' ∧ y = root x ∧ y' = root x' :=
  ⟨fun h ↦ h.elim (fun ⟨h1, _⟩ ↦ False.elim (hx h1)) id, fun h ↦ Or.inr h⟩

/-- The **family corona** `familyCorona G H` of `G` on `V` by a family `H x` on `W x`. -/
@[expose]
def familyCorona (G : SimpleGraph V) (H : ∀ x : V, SimpleGraph (W x)) :
    SimpleGraph (V ⊕ (Σ x : V, W x)) where
  Adj a b := match a, b with
    | .inl x, .inl x' => G.Adj x x'
    | .inl x, .inr ⟨x', _⟩ => x = x'
    | .inr ⟨x, _⟩, .inl x' => x = x'
    | .inr ⟨x, y⟩, .inr ⟨x', y'⟩ => ∃ h : x = x', (H x).Adj y (h.symm ▸ y')
  symm := ⟨fun {a b} hab ↦ by
    rcases a with x | ⟨x, y⟩ <;> rcases b with x' | ⟨x', y'⟩
    · exact hab.symm
    · exact hab.symm
    · exact hab.symm
    · obtain ⟨h, hadj⟩ := hab; subst h; exact ⟨rfl, hadj.symm⟩⟩
  loopless := ⟨fun a ha ↦ by
    rcases a with x | ⟨x, y⟩
    · exact G.ne_of_adj ha rfl
    · obtain ⟨_, hadj⟩ := ha; exact (H x).ne_of_adj hadj rfl⟩

@[simp, grind =]
lemma familyCorona_adj_inl_inl {G : SimpleGraph V} {H : ∀ x : V, SimpleGraph (W x)} {x x' : V} :
    (familyCorona G H).Adj (.inl x) (.inl x') ↔ G.Adj x x' := Iff.rfl

@[simp, grind =]
lemma familyCorona_adj_inl_inr {G : SimpleGraph V} {H : ∀ x : V, SimpleGraph (W x)}
    {x : V} {b : Σ x' : V, W x'} :
    (familyCorona G H).Adj (.inl x) (.inr b) ↔ x = b.1 := Iff.rfl

@[simp, grind =]
lemma familyCorona_adj_inr_inl {G : SimpleGraph V} {H : ∀ x : V, SimpleGraph (W x)}
    {a : Σ x : V, W x} {x' : V} :
    (familyCorona G H).Adj (.inr a) (.inl x') ↔ a.1 = x' := Iff.rfl

@[simp, grind =]
lemma familyCorona_adj_inr_inr {G : SimpleGraph V} {H : ∀ x : V, SimpleGraph (W x)}
    {a b : Σ x : V, W x} :
    (familyCorona G H).Adj (.inr a) (.inr b) ↔
      ∃ h : a.1 = b.1, (H a.1).Adj a.2 (h.symm ▸ b.2) := Iff.rfl

/-- Isomorphism between `familyCorona G H` and
`rootedProd G (fun x ↦ (⊤ : SimpleGraph Unit).join (H x))`. -/
@[expose]
def familyCoronaIsoRootedProd (G : SimpleGraph V) (H : ∀ x : V, SimpleGraph (W x)) :
    familyCorona G H ≃g
      rootedProd G (fun x : V ↦ (⊤ : SimpleGraph Unit).join (H x))
        (fun _ ↦ Sum.inl ()) where
  toEquiv :=
    { toFun := fun | .inl x => ⟨x, .inl ()⟩ | .inr ⟨x, y⟩ => ⟨x, .inr y⟩
      invFun := fun | ⟨x, .inl _⟩ => .inl x | ⟨x, .inr y⟩ => .inr ⟨x, y⟩
      left_inv := fun | .inl _ => rfl | .inr ⟨_, _⟩ => rfl
      right_inv := fun | ⟨_, .inl ()⟩ => rfl | ⟨_, .inr _⟩ => rfl }
  map_rel_iff' := by
    intro a b
    rcases a with x | ⟨x, y⟩ <;> rcases b with x' | ⟨x', y'⟩
    · simp only [Equiv.coe_fn_mk, rootedProd_adj, familyCorona_adj_inl_inl]
      refine ⟨?_, fun h ↦ Or.inr (by simp [h])⟩
      rintro (⟨rfl, hadj⟩ | ⟨hadj, _⟩)
      · exact False.elim ((⊤ : SimpleGraph Unit).ne_of_adj hadj rfl)
      · exact hadj
    · simp only [Equiv.coe_fn_mk, rootedProd_adj, familyCorona_adj_inl_inr]
      refine ⟨fun h ↦ h.elim (fun ⟨h1, _⟩ ↦ h1) (fun ⟨_, _, hf⟩ ↦ absurd hf (by simp)), ?_⟩
      rintro rfl; exact Or.inl ⟨rfl, trivial⟩
    · simp only [Equiv.coe_fn_mk, rootedProd_adj, familyCorona_adj_inr_inl]
      refine ⟨fun h ↦ h.elim (fun ⟨h1, _⟩ ↦ h1) (fun ⟨_, hf, _⟩ ↦ absurd hf (by simp)), ?_⟩
      rintro rfl; exact Or.inl ⟨rfl, trivial⟩
    · simp only [Equiv.coe_fn_mk, rootedProd_adj, familyCorona_adj_inr_inr]
      refine ⟨fun h ↦ h.elim (fun ⟨h1, hadj⟩ ↦ ⟨h1, by subst h1; exact hadj⟩)
          (fun ⟨_, hf, _⟩ ↦ absurd hf (by simp)), ?_⟩
      rintro ⟨rfl, hadj⟩; exact Or.inl ⟨rfl, hadj⟩

/-- Isomorphism between the constant-fiber family corona `familyCorona G (fun _ ↦ H₀)` and
`G.corona H₀`. -/
@[expose]
def familyCoronaConstIso {V' : Type u} {W' : Type v} (G : SimpleGraph V') (H₀ : SimpleGraph W') :
    familyCorona G (fun _ ↦ H₀) ≃g G.corona H₀ where
  toEquiv :=
    { toFun := fun | .inl x => .inl x | .inr ⟨x, y⟩ => .inr (x, y)
      invFun := fun | .inl x => .inl x | .inr (x, y) => .inr ⟨x, y⟩
      left_inv := fun | .inl _ => rfl | .inr ⟨_, _⟩ => rfl
      right_inv := fun | .inl _ => rfl | .inr (_, _) => rfl }
  map_rel_iff' := by
    intro a b
    rcases a with x | ⟨x, y⟩ <;> rcases b with x' | ⟨x', y'⟩
    · rfl
    · rfl
    · rfl
    · simp only [Equiv.coe_fn_mk, SimpleGraph.corona_def, familyCorona_adj_inr_inr]
      exact ⟨fun ⟨h, hadj⟩ ↦ by subst h; exact ⟨rfl, hadj⟩,
        fun ⟨h, hadj⟩ ↦ by subst h; exact ⟨rfl, hadj⟩⟩

end GraphOperations

end Papers.arxiv_2306_07354

end
