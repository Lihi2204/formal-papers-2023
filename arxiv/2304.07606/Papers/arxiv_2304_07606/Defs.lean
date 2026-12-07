module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davood Bakhshesh, Michael A. Henning,
   Dinabandhu Pradhan, "Singleton Coalition Graph Chains", arXiv:2304.07606,
   https://arxiv.org/abs/2304.07606. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Coalition
public import PaperLib.Combinatorics.Domination.Corona
public import PaperLib.Combinatorics.Domination.Join
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Combinatorics.SimpleGraph.UniversalVerts
public import Mathlib.Data.ENat.Basic
public import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Foundations, SC-Chains, and Graph Families for Singleton Coalition Graph Chains

Foundational definitions, chain predicates, concrete graph families, and structural classes for
"Singleton Coalition Graph Chains" by Davood Bakhshesh, Michael A. Henning, and Dinabandhu
Pradhan (`arXiv:2304.07606v1`).

## Main declarations

- **Singleton-partition graphs and singleton coalition graphs**: `IsSingletonPartitionGraph`,
  `isSingletonPartitionGraph_iff_coalitionNumber`, `isSingletonPartitionGraph_iff_forall`,
  `observation_one`, `singletonCoalitionGraph`, `singletonCoalitionGraphIsoCoalitionGraphBot`,
  `singletonCoalitionGraphIso`, `isSingletonPartitionGraph_iff_induce_ne`,
  `singletonCoalitionGraphInduceNeIso`.
- **Iterated singleton coalition graphs and SC-chains**: `iterSingletonCoalitionGraph`,
  `IsMaxFiniteSCChain`, `sccLength`, `HasMaxSCChain1`, `HasMaxSCChain2`, `HasMaxSCChain3`,
  `HasMaxSCChain4`, `HasMaxSCChain5`, `HasInfiniteConstSCChain`, `HasInfiniteAltSCChain`.
- **Concrete graph families**: `pendantCompleteGraph`, `m1Graph`, `m2Graph`, `m3Graph`,
  `m4Graph`, `joinBotPlusEdgeGraph`.
- **Structural graph families**: `IsInF1`, `IsInH1`, `IsInF21`, `IsInF22`, `IsInF23`, `IsInF2`,
  `IsInF23Repaired`, `IsInF2Repaired`, `IsInH21`, `IsInH22`, `IsInH23`, `IsInH2`.

## Source correspondence

Formalizes Section 1 (`Observation 1`, `Singleton_Coalition_15_April_2023.tex:298-301`;
SP-graphs, SC-graphs, $G$-SC chains, $L_{\mathrm{SCC}}$, lines 230--245), Section 2
(Definitions 1--2, lines 282--315), Section 3 (Definitions 3--4, lines 347--535), and Section 4
concrete graphs ($M_1, M_2, M_3, M_4$, and $(K_2 + \overline{K}_{n-2}) + e$, lines 777--936) of
`arXiv:2304.07606v1` (`Singleton_Coalition_15_April_2023.tex`).

## Formalization Notes

1. `observation_one` drops the unused `IsSingletonPartitionGraph G` and `x ≠ y` hypotheses from
   Observation 1 (`Singleton_Coalition_15_April_2023.tex:298-301`) as a strict generalization.
2. Definition 3(c) (`Singleton_Coalition_15_April_2023.tex:370-375`) requires both
   $L_1 \ne \emptyset$ and $R_2 \ne \emptyset$, which excludes graphs with $L_2 \ne \emptyset$ and
   $L_1 = \emptyset$ or $R_2 = \emptyset$ (such as $K_3 \oplus K_3$). Both the literal family
   `IsInF2` (`IsInF23`) and the repaired family `IsInF2Repaired` (`IsInF23Repaired`) are provided
   here; explicit counterexamples are formalized in `Papers.arxiv_2304_07606.MinDegreeTwo`.
-/

public section

namespace Papers.arxiv_2304_07606

open SimpleGraph

/-! ### 1. Basic Graph Helpers and Minimum Degree -/

section Helpers

variable {V W : Type*}

/-- A singleton set `{u}` dominates `G` if and only if `u` is a universal (full) vertex of `G`. -/
lemma isDominatingSet_singleton_iff_isUniversal (G : SimpleGraph V) (u : V) :
    G.IsDominatingSet ({u} : Set V) ↔ G.IsUniversal u := by
  refine ⟨fun h w hne ↦ ?_, fun h w hw ↦ ?_⟩
  · obtain ⟨v, hv, hadj⟩ := h w (by simpa using hne.symm)
    rw [Set.mem_singleton_iff] at hv
    exact (hv ▸ hadj).symm
  · exact ⟨u, rfl, (h (by simpa using hw : w ≠ u).symm).symm⟩

/-- Graph isomorphism preserves universal (full) vertices. -/
lemma isUniversal_map_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (u : V) :
    H.IsUniversal (e u) ↔ G.IsUniversal u := by
  refine ⟨fun h v hne ↦ ?_, fun h w hne ↦ ?_⟩
  · exact e.map_adj_iff.mp (h (e.injective.ne hne))
  · have hne' : u ≠ e.symm w := fun heq ↦ hne (by simp [heq])
    simpa using e.map_adj_iff.mpr (h hne')

/-- Decidability of `G.IsUniversal u` for a finite decidable graph. -/
scoped instance instDecidableIsUniversal [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) : Decidable (G.IsUniversal u) :=
  decidable_of_iff' (∀ w : V, u ≠ w → G.Adj u w) Iff.rfl

/-- Classical minimum degree $\delta(G)$ of a finite graph, independent of `DecidableRel`. -/
noncomputable def graphMinDegree [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical exact G.minDegree

lemma graphMinDegree_eq [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    graphMinDegree G = G.minDegree := by
  let f : DecidableRel G.Adj → ℕ := fun inst ↦ @SimpleGraph.minDegree V G _ inst
  exact congrArg f (Subsingleton.elim _ ‹DecidableRel G.Adj›)

lemma graphMinDegree_eq_of_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : graphMinDegree G = graphMinDegree H := by
  classical
  rw [graphMinDegree_eq, graphMinDegree_eq]
  exact e.minDegree_eq

end Helpers

/-! ### 2. Singleton-Partition Graphs, Observation 1, and SC-Graphs -/

section SingletonCoalition

variable {V W : Type*}

/-- A finite graph `G` is a **singleton-partition graph** (SP-graph) if its discrete singleton
partition `⊥` is a coalition partition of `G`. -/
def IsSingletonPartitionGraph [Fintype V] (G : SimpleGraph V) : Prop := by
  classical exact G.IsCoalitionPartition (⊥ : Finpartition (Finset.univ : Finset V))

lemma isSingletonPartitionGraph_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    IsSingletonPartitionGraph G =
      G.IsCoalitionPartition (⊥ : Finpartition (Finset.univ : Finset V)) := by
  let f : DecidableEq V → Prop := fun inst ↦
    @SimpleGraph.IsCoalitionPartition V _ inst G ⊥
  exact congrArg f (Subsingleton.elim _ ‹DecidableEq V›)

private lemma eq_bot_of_parts_card_eq_univ [Fintype V] [DecidableEq V]
    (π : Finpartition (Finset.univ : Finset V)) (hcard : π.parts.card = Fintype.card V) :
    π = ⊥ := by
  have hsum : ∑ A ∈ π.parts, A.card = Fintype.card V := by
    simpa [Finset.card_univ] using π.sum_card_parts
  have hge1 : ∀ A ∈ π.parts, 1 ≤ A.card := fun A hA ↦
    Finset.card_pos.mpr (π.nonempty_of_mem_parts hA)
  have hall1 : ∀ A ∈ π.parts, A.card = 1 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨A, hA, hne⟩ := hnot
    have hgt : 1 < A.card := Nat.lt_of_le_of_ne (hge1 A hA) (Ne.symm hne)
    have hlt : ∑ B ∈ π.parts, 1 < ∑ B ∈ π.parts, B.card :=
      Finset.sum_lt_sum hge1 ⟨A, hA, hgt⟩
    simp only [Finset.sum_const, smul_eq_mul, mul_one, hcard, hsum] at hlt
    omega
  ext A
  rw [Finpartition.mem_bot_iff]
  refine ⟨fun hA ↦ ?_, ?_⟩
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hall1 A hA)
    exact ⟨x, Finset.mem_univ x, hx.symm⟩
  · rintro ⟨x, _, rfl⟩
    have hxsup : x ∈ π.parts.sup id := by rw [π.sup_parts]; exact Finset.mem_univ x
    obtain ⟨B, hB, hxB⟩ := Finset.mem_sup.mp hxsup
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (hall1 B hB)
    have hxy : x = y := Finset.mem_singleton.mp (hy ▸ hxB)
    simpa [hy, hxy] using hB

/-- A finite graph `G` is an SP-graph if and only if its coalition number equals its order `|V|`. -/
@[simp, grind =]
theorem isSingletonPartitionGraph_iff_coalitionNumber [Fintype V] (G : SimpleGraph V) :
    IsSingletonPartitionGraph G ↔ G.coalitionNumber = Fintype.card V := by
  classical
  rw [isSingletonPartitionGraph_def]
  refine ⟨fun hbot ↦ le_antisymm G.coalitionNumber_le_card ?_, fun hcn ↦ ?_⟩
  · simpa [Finpartition.card_bot] using G.card_le_coalitionNumber_of_isCoalitionPartition hbot
  · obtain ⟨π, hπ, hcard⟩ := G.exists_isCoalitionPartition_card_eq_coalitionNumber
    rwa [eq_bot_of_parts_card_eq_univ π (hcard.trans hcn)] at hπ

/-- `G` is an SP-graph if and only if every vertex is either universal (a full vertex) or forms
a singleton coalition with some vertex. -/
theorem isSingletonPartitionGraph_iff_forall [Fintype V] (G : SimpleGraph V) :
    IsSingletonPartitionGraph G ↔
      ∀ u : V, G.IsUniversal u ∨ ∃ v : V, G.IsCoalition ({u} : Set V) ({v} : Set V) := by
  classical
  rw [isSingletonPartitionGraph_def, isCoalitionPartition_iff]
  refine ⟨fun ⟨h1, _⟩ u ↦ ?_, fun h ↦ ⟨fun A hA hnA ↦ ?_, fun A hA _ ↦ ?_⟩⟩
  · by_cases hu : G.IsUniversal u
    · exact Or.inl hu
    · have hndom : ¬ G.IsDominatingSet (({u} : Finset V) : Set V) := by
        simpa [isDominatingSet_singleton_iff_isUniversal] using hu
      obtain ⟨B, hB, hcoal⟩ :=
        h1 {u} (Finpartition.mem_bot_iff.mpr ⟨u, Finset.mem_univ u, rfl⟩) hndom
      obtain ⟨v, _, rfl⟩ := Finpartition.mem_bot_iff.mp hB
      exact Or.inr ⟨v, by simpa using hcoal⟩
  · obtain ⟨u, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA
    rcases h u with hu | ⟨v, hcoal⟩
    · exact absurd ((isDominatingSet_singleton_iff_isUniversal G u).mpr hu) (by simpa using hnA)
    · exact ⟨{v}, Finpartition.mem_bot_iff.mpr ⟨v, Finset.mem_univ v, rfl⟩, by simpa using hcoal⟩
  · obtain ⟨u, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA
    simp

/-- Graph isomorphism preserves the SP-graph property. -/
lemma isSingletonPartitionGraph_iff_of_iso [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    IsSingletonPartitionGraph G ↔ IsSingletonPartitionGraph H := by
  simp only [isSingletonPartitionGraph_iff_coalitionNumber, e.coalitionNumber_eq,
    Fintype.card_congr e.toEquiv]

lemma isSingletonPartitionGraph_of_iso [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (hG : IsSingletonPartitionGraph G) :
    IsSingletonPartitionGraph H :=
  (isSingletonPartitionGraph_iff_of_iso e).mp hG

instance instDecidableIsSingletonPartitionGraph [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Decidable (IsSingletonPartitionGraph G) :=
  decidable_of_iff
    (∀ u : V, G.IsUniversal u ∨
      ∃ v : V, G.IsCoalition (({u} : Finset V) : Set V) (({v} : Finset V) : Set V))
    (by simpa [Finset.coe_singleton] using (isSingletonPartitionGraph_iff_forall G).symm)

/-- **Observation**: For non-universal vertices `x` and `y` in `G`, `{x}` and
`{y}` form a coalition if and only if `{x, y}` meets the closed neighborhood `N[v]` of every
vertex `v`. -/
theorem observation_one {G : SimpleGraph V} {x y : V} (hx : ¬ G.IsUniversal x)
    (hy : ¬ G.IsUniversal y) :
    G.IsCoalition ({x} : Set V) ({y} : Set V) ↔
      ∀ v : V, (({x, y} : Set V) ∩ G.closedNeighborSet v).Nonempty := by
  have hxdom : ¬ G.IsDominatingSet ({x} : Set V) := by
    simpa [isDominatingSet_singleton_iff_isUniversal] using hx
  have hydom : ¬ G.IsDominatingSet ({y} : Set V) := by
    simpa [isDominatingSet_singleton_iff_isUniversal] using hy
  rw [isCoalition_iff]
  refine ⟨fun ⟨_, _, _, hdom⟩ v ↦ ?_, fun h ↦ ?_⟩
  · rw [isDominatingSet_iff_setClosedNeighborSet_eq_univ, Set.eq_univ_iff_forall] at hdom
    rcases (mem_setClosedNeighborSet G ({x} ∪ {y}) v).mp (hdom v) with hv | ⟨w, hw, hadj⟩
    · simp only [Set.mem_union, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl <;> exact ⟨_, by simp, Or.inl rfl⟩
    · simp only [Set.mem_union, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl <;> exact ⟨_, by simp, Or.inr hadj.symm⟩
  · have hxy : x ≠ y := by
      rintro rfl
      refine hx fun w hxw ↦ ?_
      obtain ⟨z, hz, hzw⟩ := h w
      obtain rfl : z = x := by simpa using hz
      rcases hzw with rfl | hadj
      · exact (hxw rfl).elim
      · exact hadj.symm
    refine ⟨Set.disjoint_singleton.mpr hxy, hxdom, hydom, ?_⟩
    rw [isDominatingSet_iff_setClosedNeighborSet_eq_univ, Set.eq_univ_iff_forall]
    intro v
    obtain ⟨w, hw, hvw⟩ := h v
    rw [mem_setClosedNeighborSet]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · rcases hvw with rfl | hadj
      · exact Or.inl (by simp)
      · exact Or.inr ⟨w, by simp, hadj.symm⟩
    · rcases hvw with rfl | hadj
      · exact Or.inl (by simp)
      · exact Or.inr ⟨w, by simp, hadj.symm⟩

/-- The **singleton coalition graph** of `G` on `V`: two vertices `u` and `v` are adjacent if and
only if `{u}` and `{v}` form a coalition in `G`. -/
@[expose] def singletonCoalitionGraph (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := G.IsCoalition ({u} : Set V) ({v} : Set V)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ Set.disjoint_singleton.mp h.1 rfl⟩

@[simp, grind =]
lemma singletonCoalitionGraph_adj_iff (G : SimpleGraph V) (u v : V) :
    (singletonCoalitionGraph G).Adj u v ↔ G.IsCoalition ({u} : Set V) ({v} : Set V) := Iff.rfl

/-- Canonical isomorphism between `singletonCoalitionGraph G` and `G.coalitionGraph ⊥`. -/
noncomputable def singletonCoalitionGraphIsoCoalitionGraphBot [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    singletonCoalitionGraph G ≃g G.coalitionGraph (⊥ : Finpartition (Finset.univ : Finset V)) where
  toFun u := ⟨{u}, Finpartition.mem_bot_iff.mpr ⟨u, Finset.mem_univ u, rfl⟩⟩
  invFun A := (Finpartition.mem_bot_iff.mp A.2).choose
  left_inv u := by
    have hu := (Finpartition.mem_bot_iff.mp
      (Finpartition.mem_bot_iff.mpr ⟨u, Finset.mem_univ u, rfl⟩)).choose_spec.2
    exact Finset.singleton_injective hu
  right_inv A := by
    apply Subtype.ext
    dsimp only
    rw [(Finpartition.mem_bot_iff.mp A.2).choose_spec.2]
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, coalitionGraph_adj_iff, Finset.coe_singleton,
      singletonCoalitionGraph_adj_iff]

/-- Graph isomorphism induces an isomorphism of singleton coalition graphs. -/
def singletonCoalitionGraphIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    singletonCoalitionGraph G ≃g singletonCoalitionGraph H where
  toEquiv := e.toEquiv
  map_rel_iff' {u v} := by
    simpa [singletonCoalitionGraph_adj_iff, Set.image_singleton] using
      e.isCoalition_image_iff ({u} : Set V) ({v} : Set V)

@[simp]
lemma singletonCoalitionGraphIso_apply {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (u : V) : singletonCoalitionGraphIso e u = e u := by rfl

@[simp]
lemma singletonCoalitionGraphIso_symm_apply {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (w : W) : (singletonCoalitionGraphIso e).symm w = e.symm w := by rfl

instance instDecidableRelSingletonCoalitionGraphAdj [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : DecidableRel (singletonCoalitionGraph G).Adj :=
  fun u v ↦ decidable_of_iff'
    (G.IsCoalition (({u} : Finset V) : Set V) (({v} : Finset V) : Set V))
    (by simp [singletonCoalitionGraph_adj_iff])

/-- Any universal vertex of `G` is isolated in `singletonCoalitionGraph G`. -/
lemma isIsolated_singletonCoalitionGraph_of_isUniversal {G : SimpleGraph V} {u : V}
    (hu : G.IsUniversal u) : (singletonCoalitionGraph G).IsIsolated u := fun _ h ↦
  h.2.1 ((isDominatingSet_singleton_iff_isUniversal G u).mpr hu)

/-- In an SP-graph `G`, a vertex is isolated in `singletonCoalitionGraph G` iff it is universal
in `G`. -/
theorem isIsolated_singletonCoalitionGraph_iff_isUniversal [Fintype V] {G : SimpleGraph V}
    (hG : IsSingletonPartitionGraph G) (u : V) :
    (singletonCoalitionGraph G).IsIsolated u ↔ G.IsUniversal u := by
  refine ⟨fun hiso ↦ ?_, isIsolated_singletonCoalitionGraph_of_isUniversal⟩
  rcases (isSingletonPartitionGraph_iff_forall G).mp hG u with hu | ⟨v, hcoal⟩
  · exact hu
  · exact absurd hcoal (hiso v)

private lemma isCoalition_singleton_iff_induce_ne {G : SimpleGraph V} {u : V}
    (hu : G.IsUniversal u) {a b : V} (ha : a ≠ u) (hb : b ≠ u) :
    G.IsCoalition ({a} : Set V) ({b} : Set V) ↔
      (G.induce {v | v ≠ u}).IsCoalition ({⟨a, ha⟩} : Set {v | v ≠ u}) {⟨b, hb⟩} := by
  have hdom_iff : ∀ S : Set {v | v ≠ u}, S.Nonempty →
      (G.IsDominatingSet (Subtype.val '' S) ↔ (G.induce {v | v ≠ u}).IsDominatingSet S) := by
    intro S ⟨⟨s, hs⟩, hsS⟩
    refine ⟨fun h ⟨v, hv⟩ hvS ↦ ?_, fun h v hv ↦ ?_⟩
    · obtain ⟨w, hw, hadj⟩ := h v fun ⟨x, hxS, hxv⟩ ↦ by
        have hxeq : x = ⟨v, hv⟩ := Subtype.ext hxv
        exact hvS (hxeq ▸ hxS)
      obtain ⟨⟨x, hx⟩, hxS, rfl⟩ := hw
      exact ⟨⟨x, hx⟩, hxS, hadj⟩
    · by_cases hvu : v = u
      · subst hvu
        exact ⟨s, ⟨⟨s, hs⟩, hsS, rfl⟩, hu hs.symm⟩
      · obtain ⟨⟨w, hw⟩, hwS, hadj⟩ := h ⟨v, hvu⟩ fun hm ↦ hv ⟨⟨v, hvu⟩, hm, rfl⟩
        exact ⟨w, ⟨⟨w, hw⟩, hwS, rfl⟩, hadj⟩
  have hdisj : Disjoint ({a} : Set V) {b} ↔
      Disjoint ({⟨a, ha⟩} : Set {v | v ≠ u}) {⟨b, hb⟩} := by
    simp [Subtype.ext_iff]
  have ha_img : Subtype.val '' ({⟨a, ha⟩} : Set {v | v ≠ u}) = {a} := by simp
  have hb_img : Subtype.val '' ({⟨b, hb⟩} : Set {v | v ≠ u}) = {b} := by simp
  rw [isCoalition_iff, isCoalition_iff, hdisj, ← ha_img, ← hb_img, ← Set.image_union,
    hdom_iff _ ⟨_, Set.mem_singleton _⟩, hdom_iff _ ⟨_, Set.mem_singleton _⟩,
    hdom_iff _ ⟨_, Set.mem_union_left _ (Set.mem_singleton _)⟩]

/-- Deleting a universal vertex `u` preserves the SP-graph property. -/
theorem isSingletonPartitionGraph_iff_induce_ne [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {u : V} (hu : G.IsUniversal u) :
    IsSingletonPartitionGraph G ↔ IsSingletonPartitionGraph (G.induce {v | v ≠ u}) := by
  rw [isSingletonPartitionGraph_iff_forall, isSingletonPartitionGraph_iff_forall]
  have huniv_iff : ∀ (a : V) (ha : a ≠ u),
      G.IsUniversal a ↔ (G.induce {v | v ≠ u}).IsUniversal ⟨a, ha⟩ := by
    intro a ha
    refine ⟨fun h ⟨w, _⟩ hne ↦ h (by intro heq; exact hne (Subtype.ext heq)),
      fun h w hne ↦ ?_⟩
    by_cases hwu : w = u
    · subst hwu; exact (hu ha.symm).symm
    · exact h (w := ⟨w, hwu⟩) (fun heq ↦ hne (congrArg Subtype.val heq))
  refine ⟨fun h ⟨a, ha⟩ ↦ ?_, fun h a ↦ ?_⟩
  · rcases h a with hau | ⟨b, hcoal⟩
    · exact Or.inl ((huniv_iff a ha).mp hau)
    · have hbu : b ≠ u := fun heq ↦
        hcoal.2.2.1 ((isDominatingSet_singleton_iff_isUniversal G b).mpr (heq ▸ hu))
      exact Or.inr ⟨⟨b, hbu⟩, (isCoalition_singleton_iff_induce_ne hu ha hbu).mp hcoal⟩
  · by_cases hau : a = u
    · subst hau; exact Or.inl hu
    · rcases h ⟨a, hau⟩ with ha' | ⟨⟨b, hb⟩, hcoal⟩
      · exact Or.inl ((huniv_iff a hau).mpr ha')
      · exact Or.inr ⟨b, (isCoalition_singleton_iff_induce_ne hu hau hb).mpr hcoal⟩

/-- Deleting a universal vertex commutes with forming the singleton coalition graph. -/
def singletonCoalitionGraphInduceNeIso {G : SimpleGraph V} {u : V} (hu : G.IsUniversal u) :
    (singletonCoalitionGraph G).induce {v | v ≠ u} ≃g
      singletonCoalitionGraph (G.induce {v | v ≠ u}) where
  toEquiv := Equiv.refl _
  map_rel_iff' {a b} := by
    simpa [singletonCoalitionGraph_adj_iff] using
      (isCoalition_singleton_iff_induce_ne hu a.2 b.2).symm

end SingletonCoalition

/-! ### 3. Iterated Singleton Coalition Graphs, SC-Chains, and `sccLength` -/

section Chains

variable {V W : Type*}

/-- The `i`-th iterated singleton coalition graph starting from `G`. -/
@[expose] def iterSingletonCoalitionGraph (G : SimpleGraph V) : ℕ → SimpleGraph V
  | 0 => G
  | i + 1 => singletonCoalitionGraph (iterSingletonCoalitionGraph G i)

@[simp]
lemma iterSingletonCoalitionGraph_zero (G : SimpleGraph V) :
    iterSingletonCoalitionGraph G 0 = G := by rfl

@[simp]
lemma iterSingletonCoalitionGraph_succ (G : SimpleGraph V) (i : ℕ) :
    iterSingletonCoalitionGraph G (i + 1) =
      singletonCoalitionGraph (iterSingletonCoalitionGraph G i) := by rfl

lemma iterSingletonCoalitionGraph_step_comm (G : SimpleGraph V) (i : ℕ) :
    iterSingletonCoalitionGraph (singletonCoalitionGraph G) i =
      singletonCoalitionGraph (iterSingletonCoalitionGraph G i) := by
  induction i with
  | zero => rfl
  | succ i ih => simp [ih]

lemma iterSingletonCoalitionGraph_add (G : SimpleGraph V) (i j : ℕ) :
    iterSingletonCoalitionGraph G (i + j) =
      iterSingletonCoalitionGraph (iterSingletonCoalitionGraph G i) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc, iterSingletonCoalitionGraph_succ, ih, iterSingletonCoalitionGraph_succ]

/-- Graph isomorphism induces isomorphisms on all iterated singleton coalition graphs. -/
def iterSingletonCoalitionGraphIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    ∀ i : ℕ, iterSingletonCoalitionGraph G i ≃g iterSingletonCoalitionGraph H i
  | 0 => e
  | i + 1 => singletonCoalitionGraphIso (iterSingletonCoalitionGraphIso e i)

@[simp]
lemma iterSingletonCoalitionGraphIso_zero_apply {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u : V) : iterSingletonCoalitionGraphIso e 0 u = e u := by rfl

/-- `G` has a maximal finite SC-chain of length `m` (`G_0 → G_1 → ... → G_m`) if `G_i` is an
SP-graph for all `i < m` and `G_m` is not an SP-graph. -/
def IsMaxFiniteSCChain [Fintype V] (G : SimpleGraph V) (m : ℕ) : Prop :=
  (∀ i < m, IsSingletonPartitionGraph (iterSingletonCoalitionGraph G i)) ∧
    ¬ IsSingletonPartitionGraph (iterSingletonCoalitionGraph G m)

lemma isMaxFiniteSCChain_def [Fintype V] (G : SimpleGraph V) (m : ℕ) :
    IsMaxFiniteSCChain G m =
      ((∀ i < m, IsSingletonPartitionGraph (iterSingletonCoalitionGraph G i)) ∧
        ¬ IsSingletonPartitionGraph (iterSingletonCoalitionGraph G m)) := by rfl

lemma isMaxFiniteSCChain_unique [Fintype V] {G : SimpleGraph V} {m₁ m₂ : ℕ}
    (h₁ : IsMaxFiniteSCChain G m₁) (h₂ : IsMaxFiniteSCChain G m₂) : m₁ = m₂ := by
  by_contra hne
  rcases Nat.lt_trichotomy m₁ m₂ with hlt | heq | hgt
  · exact h₁.2 (h₂.1 m₁ hlt)
  · exact hne heq
  · exact h₂.2 (h₁.1 m₂ hgt)

lemma isMaxFiniteSCChain_of_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {m : ℕ} (hG : IsMaxFiniteSCChain G m) : IsMaxFiniteSCChain H m := by
  refine ⟨fun i hi ↦ ?_, fun hsp ↦ hG.2 ?_⟩
  · exact (isSingletonPartitionGraph_iff_of_iso (iterSingletonCoalitionGraphIso e i)).mp
      (hG.1 i hi)
  · exact (isSingletonPartitionGraph_iff_of_iso (iterSingletonCoalitionGraphIso e m)).mpr hsp

/-- The length $L_{\mathrm{SCC}}(G) \in \mathbb{N}_\infty$ of a maximal `G`-SC chain:
`0` if `G` is not an SP-graph or all graphs in an infinite chain are isomorphic to `G`,
the finite length `m` if `G_m` is the first non-SP-graph, and `⊤` (`∞`) if the chain is infinite
and contains a graph not isomorphic to `G`. -/
noncomputable def sccLength [Fintype V] (G : SimpleGraph V) : ℕ∞ := by
  classical
  exact if hG : IsSingletonPartitionGraph G then
    if hfin : ∃ m : ℕ, IsMaxFiniteSCChain G m then (Nat.find hfin : ℕ∞)
    else if ∀ i : ℕ, Nonempty (iterSingletonCoalitionGraph G i ≃g G) then 0 else ⊤
  else 0

theorem sccLength_eq_of_isMaxFiniteSCChain [Fintype V] {G : SimpleGraph V} {m : ℕ}
    (hm : IsMaxFiniteSCChain G m) : sccLength G = (m : ℕ∞) := by
  classical
  by_cases hG : IsSingletonPartitionGraph G
  · have hfin : ∃ k : ℕ, IsMaxFiniteSCChain G k := ⟨m, hm⟩
    have hfind : Nat.find hfin = m :=
      isMaxFiniteSCChain_unique (Nat.find_spec hfin) hm
    simp [sccLength, hG, hfin, hfind, -isSingletonPartitionGraph_iff_coalitionNumber]
  · have hm0 : m = 0 := by
      by_contra hmne
      exact hG (hm.1 0 (Nat.pos_of_ne_zero hmne))
    subst hm0
    simp [sccLength, hG, -isSingletonPartitionGraph_iff_coalitionNumber]

theorem sccLength_eq_zero_of_all_iso [Fintype V] {G : SimpleGraph V}
    (hsp : ∀ i : ℕ, IsSingletonPartitionGraph (iterSingletonCoalitionGraph G i))
    (hiso : ∀ i : ℕ, Nonempty (iterSingletonCoalitionGraph G i ≃g G)) :
    sccLength G = 0 := by
  classical
  have hG : IsSingletonPartitionGraph G := by simpa using hsp 0
  have hnofin : ¬ ∃ m : ℕ, IsMaxFiniteSCChain G m := fun ⟨m, hm⟩ ↦ hm.2 (hsp m)
  simp [sccLength, hG, hnofin, hiso, -isSingletonPartitionGraph_iff_coalitionNumber]

theorem sccLength_eq_top_of_infinite_noniso [Fintype V] {G : SimpleGraph V}
    (hsp : ∀ i : ℕ, IsSingletonPartitionGraph (iterSingletonCoalitionGraph G i))
    (hnoniso : ∃ i : ℕ, IsEmpty (iterSingletonCoalitionGraph G i ≃g G)) :
    sccLength G = ⊤ := by
  classical
  have hG : IsSingletonPartitionGraph G := by simpa using hsp 0
  have hnofin : ¬ ∃ m : ℕ, IsMaxFiniteSCChain G m := fun ⟨m, hm⟩ ↦ hm.2 (hsp m)
  have hnotall : ¬ ∀ i : ℕ, Nonempty (iterSingletonCoalitionGraph G i ≃g G) := by
    intro hall
    obtain ⟨i, hi⟩ := hnoniso
    exact hi.false (hall i).some
  simp [sccLength, hG, hnofin, hnotall, -isSingletonPartitionGraph_iff_coalitionNumber]

theorem sccLength_eq_of_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : sccLength G = sccLength H := by
  classical
  by_cases hG : IsSingletonPartitionGraph G
  · have hH : IsSingletonPartitionGraph H := isSingletonPartitionGraph_of_iso e hG
    by_cases hfin : ∃ m : ℕ, IsMaxFiniteSCChain G m
    · obtain ⟨m, hm⟩ := hfin
      rw [sccLength_eq_of_isMaxFiniteSCChain hm,
        sccLength_eq_of_isMaxFiniteSCChain (isMaxFiniteSCChain_of_iso e hm)]
    · have hspG : ∀ i : ℕ, IsSingletonPartitionGraph (iterSingletonCoalitionGraph G i) := by
        intro i
        by_contra hnot
        let S : ℕ → Prop := fun k ↦ ¬ IsSingletonPartitionGraph (iterSingletonCoalitionGraph G k)
        have hex : ∃ k, S k := ⟨i, hnot⟩
        let m := Nat.find hex
        refine hfin ⟨m, fun j hj ↦ ?_, Nat.find_spec hex⟩
        by_contra hjnot
        exact Nat.find_min hex hj hjnot
      have hspH : ∀ i : ℕ, IsSingletonPartitionGraph (iterSingletonCoalitionGraph H i) := fun i ↦
        isSingletonPartitionGraph_of_iso (iterSingletonCoalitionGraphIso e i) (hspG i)
      by_cases hall : ∀ i : ℕ, Nonempty (iterSingletonCoalitionGraph G i ≃g G)
      · have hallH : ∀ i : ℕ, Nonempty (iterSingletonCoalitionGraph H i ≃g H) := fun i ↦
          let ⟨f⟩ := hall i
          ⟨((iterSingletonCoalitionGraphIso e i).symm.trans f).trans e⟩
        rw [sccLength_eq_zero_of_all_iso hspG hall, sccLength_eq_zero_of_all_iso hspH hallH]
      · push Not at hall
        obtain ⟨i, hi⟩ := hall
        have hiH : IsEmpty (iterSingletonCoalitionGraph H i ≃g H) :=
          ⟨fun f ↦ hi.false (((iterSingletonCoalitionGraphIso e i).trans f).trans e.symm)⟩
        rw [sccLength_eq_top_of_infinite_noniso hspG ⟨i, hi⟩,
          sccLength_eq_top_of_infinite_noniso hspH ⟨i, hiH⟩]
  · have hH : ¬ IsSingletonPartitionGraph H := fun h ↦
      hG ((isSingletonPartitionGraph_iff_of_iso e).mpr h)
    simp [sccLength, hG, hH, -isSingletonPartitionGraph_iff_coalitionNumber]

/-- Maximal length-1 `G`-SC chain `G → H₁`. -/
def HasMaxSCChain1 [Fintype V] {W₁ : Type*} (G : SimpleGraph V) (H₁ : SimpleGraph W₁) : Prop :=
  IsMaxFiniteSCChain G 1 ∧ Nonempty (iterSingletonCoalitionGraph G 1 ≃g H₁)

lemma hasMaxSCChain1_def [Fintype V] {W₁ : Type*} (G : SimpleGraph V) (H₁ : SimpleGraph W₁) :
    HasMaxSCChain1 G H₁ =
      (IsMaxFiniteSCChain G 1 ∧ Nonempty (iterSingletonCoalitionGraph G 1 ≃g H₁)) := by rfl

/-- Maximal length-2 `G`-SC chain `G → H₁ → H₂`. -/
def HasMaxSCChain2 [Fintype V] {W₁ W₂ : Type*} (G : SimpleGraph V)
    (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) : Prop :=
  IsMaxFiniteSCChain G 2 ∧
    Nonempty (iterSingletonCoalitionGraph G 1 ≃g H₁) ∧
    Nonempty (iterSingletonCoalitionGraph G 2 ≃g H₂)

lemma hasMaxSCChain2_def [Fintype V] {W₁ W₂ : Type*} (G : SimpleGraph V)
    (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) :
    HasMaxSCChain2 G H₁ H₂ =
      (IsMaxFiniteSCChain G 2 ∧
        Nonempty (iterSingletonCoalitionGraph G 1 ≃g H₁) ∧
        Nonempty (iterSingletonCoalitionGraph G 2 ≃g H₂)) := by rfl

/-- Maximal length-3 `G`-SC chain `G → H₁ → H₂ → H₃`. -/
def HasMaxSCChain3 [Fintype V] {W₁ W₂ W₃ : Type*} (G : SimpleGraph V)
    (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) (H₃ : SimpleGraph W₃) : Prop :=
  IsMaxFiniteSCChain G 3 ∧
    Nonempty (iterSingletonCoalitionGraph G 1 ≃g H₁) ∧
    Nonempty (iterSingletonCoalitionGraph G 2 ≃g H₂) ∧
    Nonempty (iterSingletonCoalitionGraph G 3 ≃g H₃)

lemma hasMaxSCChain3_def [Fintype V] {W₁ W₂ W₃ : Type*} (G : SimpleGraph V)
    (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) (H₃ : SimpleGraph W₃) :
    HasMaxSCChain3 G H₁ H₂ H₃ =
      (IsMaxFiniteSCChain G 3 ∧
        Nonempty (iterSingletonCoalitionGraph G 1 ≃g H₁) ∧
        Nonempty (iterSingletonCoalitionGraph G 2 ≃g H₂) ∧
        Nonempty (iterSingletonCoalitionGraph G 3 ≃g H₃)) := by rfl

/-- Maximal length-4 `G`-SC chain `G → H₁ → H₂ → H₃ → H₄`. -/
def HasMaxSCChain4 [Fintype V] {W₁ W₂ W₃ W₄ : Type*} (G : SimpleGraph V)
    (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) (H₃ : SimpleGraph W₃)
    (H₄ : SimpleGraph W₄) : Prop :=
  IsMaxFiniteSCChain G 4 ∧
    Nonempty (iterSingletonCoalitionGraph G 1 ≃g H₁) ∧
    Nonempty (iterSingletonCoalitionGraph G 2 ≃g H₂) ∧
    Nonempty (iterSingletonCoalitionGraph G 3 ≃g H₃) ∧
    Nonempty (iterSingletonCoalitionGraph G 4 ≃g H₄)

lemma hasMaxSCChain4_def [Fintype V] {W₁ W₂ W₃ W₄ : Type*} (G : SimpleGraph V)
    (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) (H₃ : SimpleGraph W₃)
    (H₄ : SimpleGraph W₄) :
    HasMaxSCChain4 G H₁ H₂ H₃ H₄ =
      (IsMaxFiniteSCChain G 4 ∧
        Nonempty (iterSingletonCoalitionGraph G 1 ≃g H₁) ∧
        Nonempty (iterSingletonCoalitionGraph G 2 ≃g H₂) ∧
        Nonempty (iterSingletonCoalitionGraph G 3 ≃g H₃) ∧
        Nonempty (iterSingletonCoalitionGraph G 4 ≃g H₄)) := by rfl

/-- Maximal length-5 `G`-SC chain `G → H₁ → H₂ → H₃ → H₄ → H₅`. -/
def HasMaxSCChain5 [Fintype V] {W₁ W₂ W₃ W₄ W₅ : Type*} (G : SimpleGraph V)
    (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) (H₃ : SimpleGraph W₃)
    (H₄ : SimpleGraph W₄) (H₅ : SimpleGraph W₅) : Prop :=
  IsMaxFiniteSCChain G 5 ∧
    Nonempty (iterSingletonCoalitionGraph G 1 ≃g H₁) ∧
    Nonempty (iterSingletonCoalitionGraph G 2 ≃g H₂) ∧
    Nonempty (iterSingletonCoalitionGraph G 3 ≃g H₃) ∧
    Nonempty (iterSingletonCoalitionGraph G 4 ≃g H₄) ∧
    Nonempty (iterSingletonCoalitionGraph G 5 ≃g H₅)

lemma hasMaxSCChain5_def [Fintype V] {W₁ W₂ W₃ W₄ W₅ : Type*} (G : SimpleGraph V)
    (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) (H₃ : SimpleGraph W₃)
    (H₄ : SimpleGraph W₄) (H₅ : SimpleGraph W₅) :
    HasMaxSCChain5 G H₁ H₂ H₃ H₄ H₅ =
      (IsMaxFiniteSCChain G 5 ∧
        Nonempty (iterSingletonCoalitionGraph G 1 ≃g H₁) ∧
        Nonempty (iterSingletonCoalitionGraph G 2 ≃g H₂) ∧
        Nonempty (iterSingletonCoalitionGraph G 3 ≃g H₃) ∧
        Nonempty (iterSingletonCoalitionGraph G 4 ≃g H₄) ∧
        Nonempty (iterSingletonCoalitionGraph G 5 ≃g H₅)) := by rfl

/-- Infinite `G`-SC chain `G → H → H → ⋯` stabilizing up to isomorphism from step `1` onward. -/
def HasInfiniteConstSCChain [Fintype V] {W₁ : Type*} (G : SimpleGraph V)
    (H : SimpleGraph W₁) : Prop :=
  (∀ i : ℕ, IsSingletonPartitionGraph (iterSingletonCoalitionGraph G i)) ∧
    ∀ i : ℕ, 1 ≤ i → Nonempty (iterSingletonCoalitionGraph G i ≃g H)

lemma hasInfiniteConstSCChain_def [Fintype V] {W₁ : Type*} (G : SimpleGraph V)
    (H : SimpleGraph W₁) :
    HasInfiniteConstSCChain G H =
      ((∀ i : ℕ, IsSingletonPartitionGraph (iterSingletonCoalitionGraph G i)) ∧
        ∀ i : ℕ, 1 ≤ i → Nonempty (iterSingletonCoalitionGraph G i ≃g H)) := by rfl

/-- Infinite alternating `G`-SC chain `H₀ → H₁ → H₀ → H₁ → ⋯`. -/
def HasInfiniteAltSCChain [Fintype V] {W₀ W₁ : Type*} (G : SimpleGraph V)
    (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) : Prop :=
  (∀ i : ℕ, IsSingletonPartitionGraph (iterSingletonCoalitionGraph G i)) ∧
    ∀ k : ℕ, Nonempty (iterSingletonCoalitionGraph G (2 * k) ≃g H₀) ∧
      Nonempty (iterSingletonCoalitionGraph G (2 * k + 1) ≃g H₁)

lemma hasInfiniteAltSCChain_def [Fintype V] {W₀ W₁ : Type*} (G : SimpleGraph V)
    (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    HasInfiniteAltSCChain G H₀ H₁ =
      ((∀ i : ℕ, IsSingletonPartitionGraph (iterSingletonCoalitionGraph G i)) ∧
        ∀ k : ℕ, Nonempty (iterSingletonCoalitionGraph G (2 * k) ≃g H₀) ∧
          Nonempty (iterSingletonCoalitionGraph G (2 * k + 1) ≃g H₁)) := by rfl

lemma HasMaxSCChain1.sccLength_eq [Fintype V] {W₁ : Type*} {G : SimpleGraph V}
    {H₁ : SimpleGraph W₁} (h : HasMaxSCChain1 G H₁) : sccLength G = 1 :=
  sccLength_eq_of_isMaxFiniteSCChain h.1

lemma HasMaxSCChain2.sccLength_eq [Fintype V] {W₁ W₂ : Type*} {G : SimpleGraph V}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (h : HasMaxSCChain2 G H₁ H₂) :
    sccLength G = 2 := sccLength_eq_of_isMaxFiniteSCChain h.1

lemma HasMaxSCChain3.sccLength_eq [Fintype V] {W₁ W₂ W₃ : Type*} {G : SimpleGraph V}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} {H₃ : SimpleGraph W₃}
    (h : HasMaxSCChain3 G H₁ H₂ H₃) : sccLength G = 3 := sccLength_eq_of_isMaxFiniteSCChain h.1

lemma HasMaxSCChain4.sccLength_eq [Fintype V] {W₁ W₂ W₃ W₄ : Type*} {G : SimpleGraph V}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} {H₃ : SimpleGraph W₃} {H₄ : SimpleGraph W₄}
    (h : HasMaxSCChain4 G H₁ H₂ H₃ H₄) : sccLength G = 4 := sccLength_eq_of_isMaxFiniteSCChain h.1

lemma HasMaxSCChain5.sccLength_eq [Fintype V] {W₁ W₂ W₃ W₄ W₅ : Type*} {G : SimpleGraph V}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} {H₃ : SimpleGraph W₃} {H₄ : SimpleGraph W₄}
    {H₅ : SimpleGraph W₅} (h : HasMaxSCChain5 G H₁ H₂ H₃ H₄ H₅) : sccLength G = 5 :=
  sccLength_eq_of_isMaxFiniteSCChain h.1

lemma HasInfiniteConstSCChain.sccLength_eq_zero_of_iso [Fintype V] {W₁ : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W₁} (h : HasInfiniteConstSCChain G H)
    (he : Nonempty (G ≃g H)) : sccLength G = 0 :=
  sccLength_eq_zero_of_all_iso h.1 fun i ↦ match i with
    | 0 => ⟨Iso.refl⟩
    | i + 1 => let ⟨f⟩ := h.2 (i + 1) (Nat.succ_pos i); let ⟨e⟩ := he; ⟨f.trans e.symm⟩

lemma HasInfiniteConstSCChain.sccLength_eq_top_of_not_iso [Fintype V] {W₁ : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W₁} (h : HasInfiniteConstSCChain G H)
    (hne : IsEmpty (G ≃g H)) : sccLength G = ⊤ :=
  sccLength_eq_top_of_infinite_noniso h.1
    ⟨1, ⟨fun f ↦ let ⟨g⟩ := h.2 1 le_rfl; hne.false (f.symm.trans g)⟩⟩

lemma HasInfiniteAltSCChain.sccLength_eq_top [Fintype V] {W₀ W₁ : Type*} {G : SimpleGraph V}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} (h : HasInfiniteAltSCChain G H₀ H₁)
    (hne : IsEmpty (H₀ ≃g H₁)) : sccLength G = ⊤ :=
  sccLength_eq_top_of_infinite_noniso h.1
    ⟨1, ⟨fun f ↦ let ⟨⟨g₀⟩, ⟨g₁⟩⟩ := h.2 0; hne.false (g₀.symm.trans (f.symm.trans g₁))⟩⟩

private lemma iterOne_eq_step_zero {G : SimpleGraph V} (i : ℕ) :
    iterSingletonCoalitionGraph G (i + 1) =
      iterSingletonCoalitionGraph (singletonCoalitionGraph G) i := by
  rw [iterSingletonCoalitionGraph_step_comm, iterSingletonCoalitionGraph_succ]

private lemma isMaxFiniteSCChain_succ_of_step [Fintype V] {G : SimpleGraph V}
    (hG : IsSingletonPartitionGraph G) {m : ℕ}
    (hm : IsMaxFiniteSCChain (singletonCoalitionGraph G) m) :
    IsMaxFiniteSCChain G (m + 1) := by
  refine ⟨fun i hi ↦ ?_, by rw [iterOne_eq_step_zero]; exact hm.2⟩
  cases i with
  | zero => exact hG
  | succ i => rw [iterOne_eq_step_zero]; exact hm.1 i (Nat.lt_of_succ_lt_succ hi)

lemma hasMaxSCChain2_of_step [Fintype V] {W₁ W₂ : Type*} {G : SimpleGraph V}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (hG : IsSingletonPartitionGraph G)
    (h1 : Nonempty (singletonCoalitionGraph G ≃g H₁))
    (h2 : HasMaxSCChain1 (singletonCoalitionGraph G) H₂) : HasMaxSCChain2 G H₁ H₂ :=
  ⟨isMaxFiniteSCChain_succ_of_step hG h2.1, h1, by simpa [iterOne_eq_step_zero] using h2.2⟩

lemma hasMaxSCChain3_of_step [Fintype V] {W₁ W₂ W₃ : Type*} {G : SimpleGraph V}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} {H₃ : SimpleGraph W₃}
    (hG : IsSingletonPartitionGraph G) (h1 : Nonempty (singletonCoalitionGraph G ≃g H₁))
    (h23 : HasMaxSCChain2 (singletonCoalitionGraph G) H₂ H₃) : HasMaxSCChain3 G H₁ H₂ H₃ :=
  ⟨isMaxFiniteSCChain_succ_of_step hG h23.1, h1, by simpa [iterOne_eq_step_zero] using h23.2.1,
    by simpa [iterOne_eq_step_zero] using h23.2.2⟩

lemma hasMaxSCChain4_of_step [Fintype V] {W₁ W₂ W₃ W₄ : Type*} {G : SimpleGraph V}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} {H₃ : SimpleGraph W₃} {H₄ : SimpleGraph W₄}
    (hG : IsSingletonPartitionGraph G) (h1 : Nonempty (singletonCoalitionGraph G ≃g H₁))
    (h234 : HasMaxSCChain3 (singletonCoalitionGraph G) H₂ H₃ H₄) :
    HasMaxSCChain4 G H₁ H₂ H₃ H₄ :=
  ⟨isMaxFiniteSCChain_succ_of_step hG h234.1, h1,
    by simpa [iterOne_eq_step_zero] using h234.2.1,
    by simpa [iterOne_eq_step_zero] using h234.2.2.1,
    by simpa [iterOne_eq_step_zero] using h234.2.2.2⟩

lemma hasMaxSCChain5_of_step [Fintype V] {W₁ W₂ W₃ W₄ W₅ : Type*} {G : SimpleGraph V}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} {H₃ : SimpleGraph W₃}
    {H₄ : SimpleGraph W₄} {H₅ : SimpleGraph W₅} (hG : IsSingletonPartitionGraph G)
    (h1 : Nonempty (singletonCoalitionGraph G ≃g H₁))
    (hrest : HasMaxSCChain4 (singletonCoalitionGraph G) H₂ H₃ H₄ H₅) :
    HasMaxSCChain5 G H₁ H₂ H₃ H₄ H₅ :=
  ⟨isMaxFiniteSCChain_succ_of_step hG hrest.1, h1,
    by simpa [iterOne_eq_step_zero] using hrest.2.1,
    by simpa [iterOne_eq_step_zero] using hrest.2.2.1,
    by simpa [iterOne_eq_step_zero] using hrest.2.2.2.1,
    by simpa [iterOne_eq_step_zero] using hrest.2.2.2.2⟩

lemma hasInfiniteConstSCChain_of_step [Fintype V] {W₁ : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W₁} (hG : IsSingletonPartitionGraph G)
    (hstep : HasInfiniteConstSCChain (singletonCoalitionGraph G) H)
    (h1 : Nonempty (singletonCoalitionGraph G ≃g H)) : HasInfiniteConstSCChain G H :=
  ⟨fun i ↦ match i with | 0 => hG | i + 1 => by rw [iterOne_eq_step_zero]; exact hstep.1 i,
   fun i hi ↦ match i with
     | 0 => by omega
     | 1 => h1
     | j + 2 => by rw [iterOne_eq_step_zero]; exact hstep.2 (j + 1) (Nat.succ_pos j)⟩

lemma hasInfiniteAltSCChain_of_step [Fintype V] {W₀ W₁ : Type*} {G : SimpleGraph V}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} (hG : IsSingletonPartitionGraph G)
    (h0 : Nonempty (G ≃g H₀))
    (hstep : HasInfiniteAltSCChain (singletonCoalitionGraph G) H₁ H₀) :
    HasInfiniteAltSCChain G H₀ H₁ :=
  ⟨fun i ↦ match i with | 0 => hG | i + 1 => by rw [iterOne_eq_step_zero]; exact hstep.1 i,
   fun k ↦ ⟨match k with
     | 0 => h0
     | k + 1 => by
       rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, iterOne_eq_step_zero]
       exact (hstep.2 k).2,
     by rw [iterOne_eq_step_zero]; exact (hstep.2 k).1⟩⟩

end Chains

/-! ### 4. Concrete Graph Families -/

section ConcreteGraphs

/-- Graph on `Fin n` obtained from `K_1 ∪ K_{n-1}` by adding a single edge joining vertex `0` to
vertex `1` (used for `n ≥ 3`). -/
@[expose] def pendantCompleteGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((0 < u.1 ∧ 0 < v.1) ∨ (u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 0))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
lemma pendantCompleteGraph_adj_iff (n : ℕ) (u v : Fin n) :
    (pendantCompleteGraph n).Adj u v ↔
      u ≠ v ∧ ((0 < u.1 ∧ 0 < v.1) ∨ (u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 0)) := Iff.rfl

instance instDecidableRelPendantCompleteGraphAdj (n : ℕ) :
    DecidableRel (pendantCompleteGraph n).Adj := fun u v ↦
  inferInstanceAs <| Decidable
    (u ≠ v ∧ ((0 < u.1 ∧ 0 < v.1) ∨ (u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 0)))

/-- Symmetric adjacency predicate on `Fin n` for index pair `(a, b)`. -/
@[expose] def pairNatAdj (a b : ℕ) {n : ℕ} (u v : Fin n) : Prop :=
  (u.1 = a ∧ v.1 = b) ∨ (u.1 = b ∧ v.1 = a)

@[simp, grind =]
lemma pairNatAdj_iff (a b : ℕ) {n : ℕ} (u v : Fin n) :
    pairNatAdj a b u v ↔ (u.1 = a ∧ v.1 = b) ∨ (u.1 = b ∧ v.1 = a) := Iff.rfl

lemma pairNatAdj_symm {a b n : ℕ} {u v : Fin n} (h : pairNatAdj a b u v) : pairNatAdj a b v u :=
  h.elim (fun h1 ↦ Or.inr ⟨h1.2, h1.1⟩) fun h2 ↦ Or.inl ⟨h2.2, h2.1⟩

instance instDecidablePairNatAdj (a b n : ℕ) (u v : Fin n) :
    Decidable (pairNatAdj a b u v) :=
  inferInstanceAs <| Decidable ((u.1 = a ∧ v.1 = b) ∨ (u.1 = b ∧ v.1 = a))

/-- The 5-vertex graph `M_1` (house graph: 4-cycle `0-1-2-3-0` plus vertex `4` joined to `0` and
`1`). -/
@[expose] def m1Graph : SimpleGraph (Fin 5) where
  Adj u v := pairNatAdj 0 1 u v ∨ pairNatAdj 1 2 u v ∨ pairNatAdj 2 3 u v ∨
    pairNatAdj 3 0 u v ∨ pairNatAdj 0 4 u v ∨ pairNatAdj 1 4 u v
  symm := ⟨fun _ _ h ↦ h.imp pairNatAdj_symm fun h ↦ h.imp pairNatAdj_symm fun h ↦
    h.imp pairNatAdj_symm fun h ↦ h.imp pairNatAdj_symm fun h ↦ h.imp pairNatAdj_symm
      pairNatAdj_symm⟩
  loopless := ⟨fun _ h ↦ by simp only [pairNatAdj] at h; omega⟩

@[simp, grind =]
lemma m1Graph_adj_iff (u v : Fin 5) :
    m1Graph.Adj u v ↔ pairNatAdj 0 1 u v ∨ pairNatAdj 1 2 u v ∨ pairNatAdj 2 3 u v ∨
      pairNatAdj 3 0 u v ∨ pairNatAdj 0 4 u v ∨ pairNatAdj 1 4 u v := Iff.rfl

instance instDecidableRelM1GraphAdj : DecidableRel m1Graph.Adj := fun u v ↦
  inferInstanceAs <| Decidable (pairNatAdj 0 1 u v ∨ pairNatAdj 1 2 u v ∨ pairNatAdj 2 3 u v ∨
    pairNatAdj 3 0 u v ∨ pairNatAdj 0 4 u v ∨ pairNatAdj 1 4 u v)

/-- The 5-vertex graph `M_2`, obtained from `M_1` by adding the edge `{2, 4}`. -/
@[expose] def m2Graph : SimpleGraph (Fin 5) where
  Adj u v := m1Graph.Adj u v ∨ pairNatAdj 2 4 u v
  symm := ⟨fun _ _ h ↦ h.imp (fun h1 ↦ h1.symm) pairNatAdj_symm⟩
  loopless := ⟨fun _ h ↦ h.elim (m1Graph.loopless.irrefl _) fun h2 ↦ by
    simp only [pairNatAdj] at h2; omega⟩

@[simp, grind =]
lemma m2Graph_adj_iff (u v : Fin 5) :
    m2Graph.Adj u v ↔ m1Graph.Adj u v ∨ pairNatAdj 2 4 u v := Iff.rfl

instance instDecidableRelM2GraphAdj : DecidableRel m2Graph.Adj := fun u v ↦
  inferInstanceAs <| Decidable (m1Graph.Adj u v ∨ pairNatAdj 2 4 u v)

/-- The graph `M_3` on `Fin n` (`n ≥ 5`): triangle `{0, 1, 2}`, pendant edge `{0, 3}`, and
pendant edges `{2, k}` for `4 ≤ k`. -/
@[expose] def m3Graph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((u.1 < 3 ∧ v.1 < 3) ∨ (u.1 = 0 ∧ v.1 = 3) ∨ (u.1 = 3 ∧ v.1 = 0) ∨
    (u.1 = 2 ∧ 4 ≤ v.1) ∨ (v.1 = 2 ∧ 4 ≤ u.1))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
lemma m3Graph_adj_iff (n : ℕ) (u v : Fin n) :
    (m3Graph n).Adj u v ↔ u ≠ v ∧ ((u.1 < 3 ∧ v.1 < 3) ∨ (u.1 = 0 ∧ v.1 = 3) ∨
      (u.1 = 3 ∧ v.1 = 0) ∨ (u.1 = 2 ∧ 4 ≤ v.1) ∨ (v.1 = 2 ∧ 4 ≤ u.1)) := Iff.rfl

instance instDecidableRelM3GraphAdj (n : ℕ) : DecidableRel (m3Graph n).Adj := fun u v ↦
  inferInstanceAs <| Decidable (u ≠ v ∧ ((u.1 < 3 ∧ v.1 < 3) ∨ (u.1 = 0 ∧ v.1 = 3) ∨
    (u.1 = 3 ∧ v.1 = 0) ∨ (u.1 = 2 ∧ 4 ≤ v.1) ∨ (v.1 = 2 ∧ 4 ≤ u.1)))

/-- The graph `M_4` on `Fin n` (`n ≥ 6`), obtained from `M_3` by adding edge `{1, 4}`. -/
@[expose] def m4Graph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := (m3Graph n).Adj u v ∨ (u.1 = 1 ∧ v.1 = 4) ∨ (u.1 = 4 ∧ v.1 = 1)
  symm := ⟨fun _ _ h ↦ h.elim (fun h1 ↦ Or.inl h1.symm) fun h2 ↦ Or.inr (by tauto)⟩
  loopless := ⟨fun _ h ↦ h.elim (fun h1 ↦ (m3Graph n).loopless.irrefl _ h1) fun h2 ↦ by omega⟩

@[simp, grind =]
lemma m4Graph_adj_iff (n : ℕ) (u v : Fin n) :
    (m4Graph n).Adj u v ↔ (m3Graph n).Adj u v ∨ (u.1 = 1 ∧ v.1 = 4) ∨ (u.1 = 4 ∧ v.1 = 1) :=
  Iff.rfl

instance instDecidableRelM4GraphAdj (n : ℕ) : DecidableRel (m4Graph n).Adj := fun u v ↦
  inferInstanceAs <| Decidable ((m3Graph n).Adj u v ∨ (u.1 = 1 ∧ v.1 = 4) ∨ (u.1 = 4 ∧ v.1 = 1))

/-- Extra edge predicate on `Fin 2 ⊕ Fin m` joining `.inr 0` and `.inr 1`. -/
@[expose] def botEdgeAdj (m : ℕ) : Fin 2 ⊕ Fin m → Fin 2 ⊕ Fin m → Prop
  | .inr i, .inr j => (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0)
  | _, _ => False

@[simp, grind =]
lemma botEdgeAdj_inr_inr (m : ℕ) (i j : Fin m) :
    botEdgeAdj m (.inr i) (.inr j) ↔ (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) := Iff.rfl

@[simp, grind =]
lemma botEdgeAdj_inl_left (m : ℕ) (i : Fin 2) (v : Fin 2 ⊕ Fin m) :
    botEdgeAdj m (.inl i) v ↔ False := Iff.rfl

@[simp, grind =]
lemma botEdgeAdj_inl_right (m : ℕ) (u : Fin 2 ⊕ Fin m) (j : Fin 2) :
    botEdgeAdj m u (.inl j) ↔ False := by cases u <;> rfl

instance instDecidableBotEdgeAdj (m : ℕ) (u v : Fin 2 ⊕ Fin m) :
    Decidable (botEdgeAdj m u v) :=
  match u, v with
  | .inl _, _ => isFalse id
  | .inr _, .inl _ => isFalse id
  | .inr i, .inr j => inferInstanceAs <| Decidable ((i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0))

/-- The graph `(K_2 + \overline{K}_{n-2}) + e` on `Fin 2 ⊕ Fin (n - 2)` (`n ≥ 4`), obtained
from `K_2.join \overline{K}_{n-2}` by adding one edge inside the independent set. -/
@[expose] def joinBotPlusEdgeGraph (n : ℕ) : SimpleGraph (Fin 2 ⊕ Fin (n - 2)) where
  Adj u v := ((⊤ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin (n - 2)))).Adj u v ∨
    botEdgeAdj (n - 2) u v
  symm := ⟨fun u v h ↦ h.elim (fun h1 ↦ Or.inl h1.symm) fun h2 ↦ Or.inr (by
    cases u <;> cases v <;> simp only [botEdgeAdj] at h2 ⊢; tauto)⟩
  loopless := ⟨fun u h ↦ h.elim
    (fun h1 ↦ ((⊤ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin (n - 2)))).loopless.irrefl _ h1)
    fun h2 ↦ by
      cases u with
      | inl _ => exact h2
      | inr _ => dsimp [botEdgeAdj] at h2; omega⟩

@[simp, grind =]
lemma joinBotPlusEdgeGraph_adj_iff (n : ℕ) (u v : Fin 2 ⊕ Fin (n - 2)) :
    (joinBotPlusEdgeGraph n).Adj u v ↔
      ((⊤ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin (n - 2)))).Adj u v ∨
        botEdgeAdj (n - 2) u v := Iff.rfl

instance instDecidableRelJoinBotPlusEdgeGraphAdj (n : ℕ) :
    DecidableRel (joinBotPlusEdgeGraph n).Adj := fun u v ↦
  inferInstanceAs <| Decidable
    (((⊤ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin (n - 2)))).Adj u v ∨
      botEdgeAdj (n - 2) u v)

end ConcreteGraphs

/-! ### 5. Structural Graph Families (`F_1`, `H_1`, `F_2`, `H_2`) -/

section GraphFamilies

variable {V W : Type*}

private lemma iso_image_neighborSet {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (x : V) : H.neighborSet (e x) = e '' G.neighborSet x := by
  ext w
  refine ⟨fun hw ↦ ⟨e.symm w, ?_, e.apply_symm_apply w⟩, fun ⟨v, hv, hvw⟩ ↦ ?_⟩
  · rw [mem_neighborSet]; exact e.map_adj_iff.mp (by simpa [mem_neighborSet] using hw)
  · subst hvw; rw [mem_neighborSet, e.map_adj_iff]; exact hv

private lemma iso_isClique_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Set V) : H.IsClique (e '' S) ↔ G.IsClique S := by
  refine ⟨fun h u hu v hv hne ↦ ?_, fun h a ha b hb hne ↦ ?_⟩
  · exact e.map_adj_iff.mp (h ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ (e.injective.ne hne))
  · obtain ⟨u, hu, rfl⟩ := ha; obtain ⟨v, hv, rfl⟩ := hb
    exact e.map_adj_iff.mpr (h hu hv (fun heq ↦ hne (congrArg e heq)))

private lemma iso_isIndepSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Set V) : H.IsIndepSet (e '' S) ↔ G.IsIndepSet S := by
  refine ⟨fun h u hu v hv hne ↦ ?_, fun h a ha b hb hne ↦ ?_⟩
  · exact fun hadj ↦ h ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ (e.injective.ne hne) (e.map_adj_iff.mpr hadj)
  · obtain ⟨u, hu, rfl⟩ := ha; obtain ⟨v, hv, rfl⟩ := hb
    exact fun hadj ↦ h hu hv (fun heq ↦ hne (congrArg e heq)) (e.map_adj_iff.mp hadj)

private lemma iso_isBipartiteWith_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (A B : Set V) : H.IsBipartiteWith (e '' A) (e '' B) ↔ G.IsBipartiteWith A B := by
  refine ⟨fun h ↦ ⟨(Set.disjoint_image_iff e.injective).mp h.disjoint, fun u v huv ↦ ?_⟩,
    fun h ↦ ⟨(Set.disjoint_image_iff e.injective).mpr h.disjoint, fun a b hab ↦ ?_⟩⟩
  · rcases h.mem_of_adj (e.map_adj_iff.mpr huv) with ⟨⟨_, hu, h1⟩, ⟨_, hv, h2⟩⟩ |
      ⟨⟨_, hu, h1⟩, ⟨_, hv, h2⟩⟩
    · exact Or.inl ⟨e.injective h1 ▸ hu, e.injective h2 ▸ hv⟩
    · exact Or.inr ⟨e.injective h1 ▸ hu, e.injective h2 ▸ hv⟩
  · rcases h.mem_of_adj (e.symm.map_adj_iff.mpr (by simpa using hab)) with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl ⟨⟨e.symm a, hu, e.apply_symm_apply a⟩, ⟨e.symm b, hv, e.apply_symm_apply b⟩⟩
    · exact Or.inr ⟨⟨e.symm a, hu, e.apply_symm_apply a⟩, ⟨e.symm b, hv, e.apply_symm_apply b⟩⟩

private lemma iso_image_univ_sets {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {S : Set V} (h : S = Set.univ) : e '' S = Set.univ := by
  rw [h, Set.image_univ]; exact e.surjective.range_eq

/-- The graph family $\mathcal{F}_1$ of SP-graphs with $\delta(G) = 1$ and no full vertex. -/
def IsInF1 (G : SimpleGraph V) : Prop :=
  ∃ x y w : V, ∃ P Q : Set V,
    x ≠ y ∧ x ≠ w ∧ y ≠ w ∧
    Disjoint P Q ∧ Disjoint ({x, y, w} : Set V) P ∧ Disjoint ({x, y, w} : Set V) Q ∧
    {x, y, w} ∪ P ∪ Q = Set.univ ∧ (P ∪ Q).Nonempty ∧
    (Q.Nonempty → ∃ q₁ ∈ Q, ∃ q₂ ∈ Q, q₁ ≠ q₂) ∧
    G.neighborSet x = {y} ∧ G.neighborSet w = P ∪ Q ∧
    (∀ p ∈ P, ∀ u ∈ P ∪ Q, u ≠ p → G.Adj p u) ∧
    (∀ q ∈ Q, G.Adj y q) ∧ (∀ q : Q, ¬ (G.induce Q).IsUniversal q)

lemma isInF1_def (G : SimpleGraph V) :
    IsInF1 G =
      (∃ x y w : V, ∃ P Q : Set V,
        x ≠ y ∧ x ≠ w ∧ y ≠ w ∧
        Disjoint P Q ∧ Disjoint ({x, y, w} : Set V) P ∧ Disjoint ({x, y, w} : Set V) Q ∧
        {x, y, w} ∪ P ∪ Q = Set.univ ∧ (P ∪ Q).Nonempty ∧
        (Q.Nonempty → ∃ q₁ ∈ Q, ∃ q₂ ∈ Q, q₁ ≠ q₂) ∧
        G.neighborSet x = {y} ∧ G.neighborSet w = P ∪ Q ∧
        (∀ p ∈ P, ∀ u ∈ P ∪ Q, u ≠ p → G.Adj p u) ∧
        (∀ q ∈ Q, G.Adj y q) ∧ (∀ q : Q, ¬ (G.induce Q).IsUniversal q)) := by rfl

lemma IsInF1.of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (hG : IsInF1 G) :
    IsInF1 H := by
  rcases hG with ⟨x, y, w, P, Q, hxy, hxw, hyw, hPQ, hdP, hdQ, huniv, hne, hQ2, hNx, hNw, hP, hyQ,
    hQnu⟩
  refine ⟨e x, e y, e w, e '' P, e '' Q, e.injective.ne hxy, e.injective.ne hxw,
    e.injective.ne hyw, (Set.disjoint_image_iff e.injective).mpr hPQ, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · simpa only [Set.image_insert_eq, Set.image_singleton] using
      (Set.disjoint_image_iff e.injective).mpr hdP
  · simpa only [Set.image_insert_eq, Set.image_singleton] using
      (Set.disjoint_image_iff e.injective).mpr hdQ
  · have hu := iso_image_univ_sets e huniv
    simpa only [Set.image_union, Set.image_insert_eq, Set.image_singleton] using hu
  · rw [← Set.image_union]; exact hne.image e
  · rintro ⟨_, q, hq, rfl⟩
    obtain ⟨q₁, hq₁, q₂, hq₂, hne'⟩ := hQ2 ⟨q, hq⟩
    exact ⟨e q₁, ⟨q₁, hq₁, rfl⟩, e q₂, ⟨q₂, hq₂, rfl⟩, e.injective.ne hne'⟩
  · rw [iso_image_neighborSet e x, hNx, Set.image_singleton]
  · rw [iso_image_neighborSet e w, hNw, Set.image_union]
  · rintro _ ⟨p, hp, rfl⟩ _ (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) hne'
    · exact e.map_adj_iff.mpr (hP p hp u (Or.inl hu) (fun heq ↦ hne' (congrArg e heq)))
    · exact e.map_adj_iff.mpr (hP p hp u (Or.inr hu) (fun heq ↦ hne' (congrArg e heq)))
  · rintro _ ⟨q, hq, rfl⟩; exact e.map_adj_iff.mpr (hyQ q hq)
  · rintro ⟨_, q, hq, rfl⟩ hu
    refine hQnu ⟨q, hq⟩ fun ⟨a, ha⟩ hne ↦ ?_
    have hne' : (⟨e q, ⟨q, hq, rfl⟩⟩ : ↑(e '' Q)) ≠ ⟨e a, ⟨a, ha, rfl⟩⟩ :=
      fun heq ↦ hne (Subtype.ext (e.injective (congrArg Subtype.val heq)))
    exact e.map_adj_iff.mp (hu hne')

lemma isInF1_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsInF1 G ↔ IsInF1 H := ⟨IsInF1.of_iso e, IsInF1.of_iso e.symm⟩

/-- The graph family $\mathcal{H}_1$ of SC-graphs of graphs in $\mathcal{F}_1$. -/
def IsInH1 (H : SimpleGraph V) : Prop :=
  ∃ x₁ y₁ w₁ : V, ∃ P₁ Q₁ : Set V,
    x₁ ≠ y₁ ∧ x₁ ≠ w₁ ∧ y₁ ≠ w₁ ∧
    Disjoint P₁ Q₁ ∧ Disjoint ({x₁, y₁, w₁} : Set V) P₁ ∧ Disjoint ({x₁, y₁, w₁} : Set V) Q₁ ∧
    {x₁, y₁, w₁} ∪ P₁ ∪ Q₁ = Set.univ ∧ (P₁ ∪ Q₁).Nonempty ∧
    (Q₁.Nonempty → ∃ q₁ ∈ Q₁, ∃ q₂ ∈ Q₁, q₁ ≠ q₂) ∧
    H.IsBipartiteWith {x₁, y₁} (P₁ ∪ {w₁} ∪ Q₁) ∧
    (∀ b ∈ P₁ ∪ {w₁} ∪ Q₁, H.Adj y₁ b) ∧
    (∀ b ∈ P₁ ∪ {w₁} ∪ Q₁, H.Adj x₁ b ↔ b ∈ P₁ ∪ {w₁})

lemma isInH1_def (H : SimpleGraph V) :
    IsInH1 H =
      (∃ x₁ y₁ w₁ : V, ∃ P₁ Q₁ : Set V,
        x₁ ≠ y₁ ∧ x₁ ≠ w₁ ∧ y₁ ≠ w₁ ∧
        Disjoint P₁ Q₁ ∧ Disjoint ({x₁, y₁, w₁} : Set V) P₁ ∧ Disjoint ({x₁, y₁, w₁} : Set V) Q₁ ∧
        {x₁, y₁, w₁} ∪ P₁ ∪ Q₁ = Set.univ ∧ (P₁ ∪ Q₁).Nonempty ∧
        (Q₁.Nonempty → ∃ q₁ ∈ Q₁, ∃ q₂ ∈ Q₁, q₁ ≠ q₂) ∧
        H.IsBipartiteWith {x₁, y₁} (P₁ ∪ {w₁} ∪ Q₁) ∧
        (∀ b ∈ P₁ ∪ {w₁} ∪ Q₁, H.Adj y₁ b) ∧
        (∀ b ∈ P₁ ∪ {w₁} ∪ Q₁, H.Adj x₁ b ↔ b ∈ P₁ ∪ {w₁})) := by rfl

lemma IsInH1.of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (hG : IsInH1 G) :
    IsInH1 H := by
  rcases hG with ⟨x₁, y₁, w₁, P₁, Q₁, hxy, hxw, hyw, hPQ, hdP, hdQ, huniv, hne, hQ2, hbip, hy, hx⟩
  refine ⟨e x₁, e y₁, e w₁, e '' P₁, e '' Q₁, e.injective.ne hxy, e.injective.ne hxw,
    e.injective.ne hyw, (Set.disjoint_image_iff e.injective).mpr hPQ, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · simpa only [Set.image_insert_eq, Set.image_singleton] using
      (Set.disjoint_image_iff e.injective).mpr hdP
  · simpa only [Set.image_insert_eq, Set.image_singleton] using
      (Set.disjoint_image_iff e.injective).mpr hdQ
  · have hu := iso_image_univ_sets e huniv
    simpa only [Set.image_union, Set.image_insert_eq, Set.image_singleton] using hu
  · rw [← Set.image_union]; exact hne.image e
  · rintro ⟨_, q, hq, rfl⟩
    obtain ⟨q₁, hq₁, q₂, hq₂, hne'⟩ := hQ2 ⟨q, hq⟩
    exact ⟨e q₁, ⟨q₁, hq₁, rfl⟩, e q₂, ⟨q₂, hq₂, rfl⟩, e.injective.ne hne'⟩
  · have hb := (iso_isBipartiteWith_image_iff e {x₁, y₁} (P₁ ∪ {w₁} ∪ Q₁)).mpr hbip
    simpa only [Set.image_union, Set.image_insert_eq, Set.image_singleton] using hb
  · intro b hb
    have hb' : b ∈ e '' (P₁ ∪ {w₁} ∪ Q₁) := by
      simpa only [Set.image_union, Set.image_singleton] using hb
    rcases hb' with ⟨u, hu, rfl⟩
    exact e.map_adj_iff.mpr (hy u hu)
  · intro b hb
    have hb' : b ∈ e '' (P₁ ∪ {w₁} ∪ Q₁) := by
      simpa only [Set.image_union, Set.image_singleton] using hb
    rcases hb' with ⟨u, hu, rfl⟩
    simp [e.map_adj_iff, hx u hu, e.injective.mem_set_image, e.injective.eq_iff]

lemma isInH1_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsInH1 G ↔ IsInH1 H := ⟨IsInH1.of_iso e, IsInH1.of_iso e.symm⟩

/-- The subfamily $\mathcal{F}_2^1 \subseteq \mathcal{F}_2$. -/
def IsInF21 [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ x y z : V, ∃ R₁ : Set V,
    x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ Disjoint ({x, y, z} : Set V) R₁ ∧
    {x, y, z} ∪ R₁ = Set.univ ∧ R₁.Nonempty ∧ G.neighborSet x = {y, z} ∧ ¬ G.Adj y z ∧
    (∀ r ∈ R₁, G.Adj y r ∧ G.Adj z r) ∧ graphMinDegree G = 2 ∧ (∀ v : V, ¬ G.IsUniversal v)

lemma isInF21_def [Fintype V] (G : SimpleGraph V) :
    IsInF21 G =
      (∃ x y z : V, ∃ R₁ : Set V,
        x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ Disjoint ({x, y, z} : Set V) R₁ ∧
        {x, y, z} ∪ R₁ = Set.univ ∧ R₁.Nonempty ∧ G.neighborSet x = {y, z} ∧ ¬ G.Adj y z ∧
        (∀ r ∈ R₁, G.Adj y r ∧ G.Adj z r) ∧ graphMinDegree G = 2 ∧
        (∀ v : V, ¬ G.IsUniversal v)) := by rfl

lemma IsInF21.of_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (hG : IsInF21 G) : IsInF21 H := by
  rcases hG with ⟨x, y, z, R₁, hxy, hxz, hyz, hd, huniv, hne, hNx, hnyz, hR, hmd, hnu⟩
  refine ⟨e x, e y, e z, e '' R₁, e.injective.ne hxy, e.injective.ne hxz, e.injective.ne hyz,
    ?_, ?_, hne.image e, ?_, by simpa [e.map_adj_iff] using hnyz, ?_,
    (graphMinDegree_eq_of_iso e).symm.trans hmd, fun w hw ↦ ?_⟩
  · simpa only [Set.image_insert_eq, Set.image_singleton] using
      (Set.disjoint_image_iff e.injective).mpr hd
  · have hu := iso_image_univ_sets e huniv
    simpa only [Set.image_union, Set.image_insert_eq, Set.image_singleton] using hu
  · rw [iso_image_neighborSet e x, hNx, Set.image_insert_eq, Set.image_singleton]
  · rintro _ ⟨r, hr, rfl⟩
    exact ⟨e.map_adj_iff.mpr (hR r hr).1, e.map_adj_iff.mpr (hR r hr).2⟩
  · exact hnu (e.symm w) ((isUniversal_map_iff e (e.symm w)).mp (by simpa using hw))

/-- The subfamily $\mathcal{F}_2^2 \subseteq \mathcal{F}_2$. -/
def IsInF22 [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ x y z : V, ∃ L₁ R₁ : Set V,
    x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ Disjoint L₁ R₁ ∧
    Disjoint ({x, y, z} : Set V) L₁ ∧ Disjoint ({x, y, z} : Set V) R₁ ∧
    {x, y, z} ∪ L₁ ∪ R₁ = Set.univ ∧ L₁.Nonempty ∧ R₁.Nonempty ∧
    G.neighborSet x = {y, z} ∧ ¬ G.Adj y z ∧
    (∀ u ∈ L₁ ∪ R₁, G.Adj y u) ∧ (∀ r ∈ R₁, G.Adj z r) ∧ (∀ l ∈ L₁, ¬ G.Adj z l) ∧
    G.IsClique L₁ ∧ graphMinDegree G = 2 ∧ (∀ v : V, ¬ G.IsUniversal v)

lemma isInF22_def [Fintype V] (G : SimpleGraph V) :
    IsInF22 G =
      (∃ x y z : V, ∃ L₁ R₁ : Set V,
        x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ Disjoint L₁ R₁ ∧
        Disjoint ({x, y, z} : Set V) L₁ ∧ Disjoint ({x, y, z} : Set V) R₁ ∧
        {x, y, z} ∪ L₁ ∪ R₁ = Set.univ ∧ L₁.Nonempty ∧ R₁.Nonempty ∧
        G.neighborSet x = {y, z} ∧ ¬ G.Adj y z ∧
        (∀ u ∈ L₁ ∪ R₁, G.Adj y u) ∧ (∀ r ∈ R₁, G.Adj z r) ∧ (∀ l ∈ L₁, ¬ G.Adj z l) ∧
        G.IsClique L₁ ∧ graphMinDegree G = 2 ∧ (∀ v : V, ¬ G.IsUniversal v)) := by rfl

lemma IsInF22.of_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (hG : IsInF22 G) : IsInF22 H := by
  rcases hG with ⟨x, y, z, L₁, R₁, hxy, hxz, hyz, hLR, hdL, hdR, huniv, hLne, hRne, hNx, hnyz, hy,
    hzR, hnzL, hLclq, hmd, hnu⟩
  refine ⟨e x, e y, e z, e '' L₁, e '' R₁, e.injective.ne hxy, e.injective.ne hxz,
    e.injective.ne hyz, (Set.disjoint_image_iff e.injective).mpr hLR, ?_, ?_, ?_,
    hLne.image e, hRne.image e, ?_, by simpa [e.map_adj_iff] using hnyz, ?_, ?_, ?_,
    (iso_isClique_image_iff e L₁).mpr hLclq, (graphMinDegree_eq_of_iso e).symm.trans hmd,
    fun w hw ↦ ?_⟩
  · simpa only [Set.image_insert_eq, Set.image_singleton] using
      (Set.disjoint_image_iff e.injective).mpr hdL
  · simpa only [Set.image_insert_eq, Set.image_singleton] using
      (Set.disjoint_image_iff e.injective).mpr hdR
  · have hu := iso_image_univ_sets e huniv
    simpa only [Set.image_union, Set.image_insert_eq, Set.image_singleton] using hu
  · rw [iso_image_neighborSet e x, hNx, Set.image_insert_eq, Set.image_singleton]
  · rintro _ (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact e.map_adj_iff.mpr (hy u (Or.inl hu))
    · exact e.map_adj_iff.mpr (hy u (Or.inr hu))
  · rintro _ ⟨r, hr, rfl⟩; exact e.map_adj_iff.mpr (hzR r hr)
  · rintro _ ⟨l, hl, rfl⟩; simpa [e.map_adj_iff] using hnzL l hl
  · exact hnu (e.symm w) ((isUniversal_map_iff e (e.symm w)).mp (by simpa using hw))

/-- Shared structural core of $\mathcal{F}_2^3$ (and its repaired variant) given vertices
`x, y, z` and partition sets `L₁, R₁, R₂, L₂, W`. -/
def IsInF23Core [Fintype V] (G : SimpleGraph V) (x y z : V) (L₁ R₁ R₂ L₂ W : Set V) : Prop :=
  x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
  Disjoint L₁ R₁ ∧ Disjoint L₁ R₂ ∧ Disjoint L₁ L₂ ∧
  Disjoint R₁ R₂ ∧ Disjoint R₁ L₂ ∧ Disjoint R₂ L₂ ∧
  Disjoint ({x, y, z} : Set V) (L₁ ∪ R₁ ∪ R₂ ∪ L₂) ∧
  {x, y, z} ∪ L₁ ∪ R₁ ∪ R₂ ∪ L₂ = Set.univ ∧
  W ⊆ L₁ ∪ R₁ ∪ R₂ ∪ L₂ ∧ L₂ ⊆ W ∧ W.Nonempty ∧
  G.neighborSet x = {y, z} ∧ G.IsClique W ∧
  (∀ w ∈ W, ∀ u ∈ L₁ ∪ R₁ ∪ R₂, u ≠ w → G.Adj w u) ∧
  (∀ u ∈ L₁ ∪ R₁, G.Adj y u) ∧ (∀ u ∈ R₂ ∪ L₂, ¬ G.Adj y u) ∧
  (∀ u ∈ R₁ ∪ R₂, G.Adj z u) ∧ (∀ u ∈ L₁ ∪ L₂, ¬ G.Adj z u) ∧
  (∀ r ∈ R₁, (∀ l ∈ L₁, G.Adj r l) ∨ (∀ r₂ ∈ R₂, G.Adj r r₂)) ∧
  ((¬ G.Adj y z ∧ G.IsClique L₁ ∧ G.IsClique R₂) ∨
    (G.Adj y z ∧
      (∀ l ∈ L₁, (∀ l' ∈ L₁, l' ≠ l → G.Adj l l') ∨ (∀ r₂ ∈ R₂, G.Adj l r₂)) ∧
      (∀ r₂ ∈ R₂, (∀ l ∈ L₁, G.Adj r₂ l) ∨ (∀ r₂' ∈ R₂, r₂' ≠ r₂ → G.Adj r₂ r₂')))) ∧
  graphMinDegree G = 2 ∧ (∀ v : V, ¬ G.IsUniversal v)

lemma isInF23Core_def [Fintype V] (G : SimpleGraph V) (x y z : V)
    (L₁ R₁ R₂ L₂ W : Set V) :
    IsInF23Core G x y z L₁ R₁ R₂ L₂ W =
      (x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      Disjoint L₁ R₁ ∧ Disjoint L₁ R₂ ∧ Disjoint L₁ L₂ ∧
      Disjoint R₁ R₂ ∧ Disjoint R₁ L₂ ∧ Disjoint R₂ L₂ ∧
      Disjoint ({x, y, z} : Set V) (L₁ ∪ R₁ ∪ R₂ ∪ L₂) ∧
      {x, y, z} ∪ L₁ ∪ R₁ ∪ R₂ ∪ L₂ = Set.univ ∧
      W ⊆ L₁ ∪ R₁ ∪ R₂ ∪ L₂ ∧ L₂ ⊆ W ∧ W.Nonempty ∧
      G.neighborSet x = {y, z} ∧ G.IsClique W ∧
      (∀ w ∈ W, ∀ u ∈ L₁ ∪ R₁ ∪ R₂, u ≠ w → G.Adj w u) ∧
      (∀ u ∈ L₁ ∪ R₁, G.Adj y u) ∧ (∀ u ∈ R₂ ∪ L₂, ¬ G.Adj y u) ∧
      (∀ u ∈ R₁ ∪ R₂, G.Adj z u) ∧ (∀ u ∈ L₁ ∪ L₂, ¬ G.Adj z u) ∧
      (∀ r ∈ R₁, (∀ l ∈ L₁, G.Adj r l) ∨ (∀ r₂ ∈ R₂, G.Adj r r₂)) ∧
      ((¬ G.Adj y z ∧ G.IsClique L₁ ∧ G.IsClique R₂) ∨
        (G.Adj y z ∧
          (∀ l ∈ L₁, (∀ l' ∈ L₁, l' ≠ l → G.Adj l l') ∨ (∀ r₂ ∈ R₂, G.Adj l r₂)) ∧
          (∀ r₂ ∈ R₂, (∀ l ∈ L₁, G.Adj r₂ l) ∨ (∀ r₂' ∈ R₂, r₂' ≠ r₂ → G.Adj r₂ r₂')))) ∧
      graphMinDegree G = 2 ∧ (∀ v : V, ¬ G.IsUniversal v)) := by rfl

private lemma IsInF23Core.of_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {x y z : V} {L₁ R₁ R₂ L₂ W₀ : Set V}
    (h : IsInF23Core G x y z L₁ R₁ R₂ L₂ W₀) :
    IsInF23Core H (e x) (e y) (e z) (e '' L₁) (e '' R₁) (e '' R₂) (e '' L₂) (e '' W₀) := by
  rcases h with ⟨hxy, hxz, hyz, d1, d2, d3, d4, d5, d6, dxyz, huniv, hWsub, hL2W, hWne, hNx,
    hWclq, hWu, hy1, hny2, hz1, hnz2, hR1, hyz_cases, hmd, hnu⟩
  refine ⟨e.injective.ne hxy, e.injective.ne hxz, e.injective.ne hyz,
    (Set.disjoint_image_iff e.injective).mpr d1, (Set.disjoint_image_iff e.injective).mpr d2,
    (Set.disjoint_image_iff e.injective).mpr d3, (Set.disjoint_image_iff e.injective).mpr d4,
    (Set.disjoint_image_iff e.injective).mpr d5, (Set.disjoint_image_iff e.injective).mpr d6,
    ?_, ?_, ?_, Set.image_mono hL2W, hWne.image e, ?_, (iso_isClique_image_iff e W₀).mpr hWclq,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, (graphMinDegree_eq_of_iso e).symm.trans hmd, fun v hv ↦ ?_⟩
  · simpa only [Set.image_union, Set.image_insert_eq, Set.image_singleton] using
      (Set.disjoint_image_iff e.injective).mpr dxyz
  · have hu := iso_image_univ_sets e huniv
    simpa only [Set.image_union, Set.image_insert_eq, Set.image_singleton] using hu
  · simpa only [Set.image_union] using Set.image_mono (f := e) hWsub
  · rw [iso_image_neighborSet e x, hNx, Set.image_insert_eq, Set.image_singleton]
  · rintro _ ⟨w, hw, rfl⟩ u hu hne
    have hu' : u ∈ e '' (L₁ ∪ R₁ ∪ R₂) := by simpa only [Set.image_union] using hu
    rcases hu' with ⟨a, ha, rfl⟩
    exact e.map_adj_iff.mpr (hWu w hw a ha fun heq ↦ hne (congrArg e heq))
  · rintro _ (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact e.map_adj_iff.mpr (hy1 u (Or.inl hu))
    · exact e.map_adj_iff.mpr (hy1 u (Or.inr hu))
  · rintro _ (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · simpa [e.map_adj_iff] using hny2 u (Or.inl hu)
    · simpa [e.map_adj_iff] using hny2 u (Or.inr hu)
  · rintro _ (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact e.map_adj_iff.mpr (hz1 u (Or.inl hu))
    · exact e.map_adj_iff.mpr (hz1 u (Or.inr hu))
  · rintro _ (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · simpa [e.map_adj_iff] using hnz2 u (Or.inl hu)
    · simpa [e.map_adj_iff] using hnz2 u (Or.inr hu)
  · rintro _ ⟨r, hr, rfl⟩
    rcases hR1 r hr with hl | hr2
    · exact Or.inl (by rintro _ ⟨l, hl', rfl⟩; exact e.map_adj_iff.mpr (hl l hl'))
    · exact Or.inr (by rintro _ ⟨r₂, hr₂, rfl⟩; exact e.map_adj_iff.mpr (hr2 r₂ hr₂))
  · rcases hyz_cases with ⟨hny, hLc, hRc⟩ | ⟨hy, hL, hR⟩
    · exact Or.inl ⟨by simpa [e.map_adj_iff] using hny,
        (iso_isClique_image_iff e L₁).mpr hLc, (iso_isClique_image_iff e R₂).mpr hRc⟩
    · refine Or.inr ⟨e.map_adj_iff.mpr hy, ?_, ?_⟩
      · rintro _ ⟨l, hl, rfl⟩
        rcases hL l hl with hll | lr2
        · refine Or.inl ?_
          rintro _ ⟨l', hl', rfl⟩ hne
          exact e.map_adj_iff.mpr (hll l' hl' fun heq ↦ hne (congrArg e heq))
        · exact Or.inr (by rintro _ ⟨r₂, hr₂, rfl⟩; exact e.map_adj_iff.mpr (lr2 r₂ hr₂))
      · rintro _ ⟨r₂, hr₂, rfl⟩
        rcases hR r₂ hr₂ with r2l | r2r2
        · exact Or.inl (by rintro _ ⟨l, hl, rfl⟩; exact e.map_adj_iff.mpr (r2l l hl))
        · refine Or.inr ?_
          rintro _ ⟨r₂', hr₂', rfl⟩ hne
          exact e.map_adj_iff.mpr (r2r2 r₂' hr₂' fun heq ↦ hne (congrArg e heq))
  · exact hnu (e.symm v) ((isUniversal_map_iff e (e.symm v)).mp (by simpa using hv))

/-- Literal compiled Definition 3(c) (`Singleton_Coalition_15_April_2023.tex:370-375`) subfamily
$\mathcal{F}_2^3 \subseteq \mathcal{F}_2$. -/
def IsInF23 [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ x y z : V, ∃ L₁ R₁ R₂ L₂ W : Set V,
    L₁.Nonempty ∧ R₂.Nonempty ∧ IsInF23Core G x y z L₁ R₁ R₂ L₂ W

lemma isInF23_def [Fintype V] (G : SimpleGraph V) :
    IsInF23 G =
      (∃ x y z : V, ∃ L₁ R₁ R₂ L₂ W : Set V,
        L₁.Nonempty ∧ R₂.Nonempty ∧ IsInF23Core G x y z L₁ R₁ R₂ L₂ W) := by rfl

/-- Repaired subfamily $\mathcal{F}_{2,\mathrm{rep}}^3$, relaxing $L_1 \ne \emptyset \wedge
R_2 \ne \emptyset$ to $(L_1 \cup L_2) \ne \emptyset \wedge (R_2 \cup L_2) \ne \emptyset$. -/
def IsInF23Repaired [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ x y z : V, ∃ L₁ R₁ R₂ L₂ W : Set V,
    (L₁ ∪ L₂).Nonempty ∧ (R₂ ∪ L₂).Nonempty ∧ IsInF23Core G x y z L₁ R₁ R₂ L₂ W

lemma isInF23Repaired_def [Fintype V] (G : SimpleGraph V) :
    IsInF23Repaired G =
      (∃ x y z : V, ∃ L₁ R₁ R₂ L₂ W : Set V,
        (L₁ ∪ L₂).Nonempty ∧ (R₂ ∪ L₂).Nonempty ∧ IsInF23Core G x y z L₁ R₁ R₂ L₂ W) := by rfl

lemma IsInF23.isInF23Repaired [Fintype V] {G : SimpleGraph V} (h : IsInF23 G) :
    IsInF23Repaired G := by
  rcases h with ⟨x, y, z, L₁, R₁, R₂, L₂, W, hL₁, hR₂, hcore⟩
  exact ⟨x, y, z, L₁, R₁, R₂, L₂, W, hL₁.mono Set.subset_union_left,
    hR₂.mono Set.subset_union_left, hcore⟩

lemma IsInF23.of_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (hG : IsInF23 G) : IsInF23 H := by
  rcases hG with ⟨x, y, z, L₁, R₁, R₂, L₂, W₀, h1, h2, hcore⟩
  exact ⟨e x, e y, e z, e '' L₁, e '' R₁, e '' R₂, e '' L₂, e '' W₀, h1.image e, h2.image e,
    hcore.of_iso e⟩

lemma IsInF23Repaired.of_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : IsInF23Repaired G) : IsInF23Repaired H := by
  rcases hG with ⟨x, y, z, L₁, R₁, R₂, L₂, W₀, h1, h2, hcore⟩
  exact ⟨e x, e y, e z, e '' L₁, e '' R₁, e '' R₂, e '' L₂, e '' W₀,
    by rw [← Set.image_union]; exact h1.image e,
    by rw [← Set.image_union]; exact h2.image e, hcore.of_iso e⟩

/-- Literal compiled family $\mathcal{F}_2 = \mathcal{F}_2^1 \cup \mathcal{F}_2^2 \cup
\mathcal{F}_2^3$. -/
def IsInF2 [Fintype V] (G : SimpleGraph V) : Prop :=
  IsInF21 G ∨ IsInF22 G ∨ IsInF23 G

lemma isInF2_def [Fintype V] (G : SimpleGraph V) :
    IsInF2 G = (IsInF21 G ∨ IsInF22 G ∨ IsInF23 G) := by rfl

/-- Repaired family $\mathcal{F}_{2,\mathrm{rep}} = \mathcal{F}_2^1 \cup \mathcal{F}_2^2 \cup
\mathcal{F}_{2,\mathrm{rep}}^3$. -/
def IsInF2Repaired [Fintype V] (G : SimpleGraph V) : Prop :=
  IsInF21 G ∨ IsInF22 G ∨ IsInF23Repaired G

lemma isInF2Repaired_def [Fintype V] (G : SimpleGraph V) :
    IsInF2Repaired G = (IsInF21 G ∨ IsInF22 G ∨ IsInF23Repaired G) := by rfl

lemma IsInF2.isInF2Repaired [Fintype V] {G : SimpleGraph V} (h : IsInF2 G) : IsInF2Repaired G :=
  h.imp id fun h23 ↦ h23.imp id IsInF23.isInF23Repaired

lemma IsInF21.iff_of_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsInF21 G ↔ IsInF21 H := ⟨IsInF21.of_iso e, IsInF21.of_iso e.symm⟩

lemma IsInF22.iff_of_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsInF22 G ↔ IsInF22 H := ⟨IsInF22.of_iso e, IsInF22.of_iso e.symm⟩

lemma IsInF23.iff_of_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsInF23 G ↔ IsInF23 H := ⟨IsInF23.of_iso e, IsInF23.of_iso e.symm⟩

lemma IsInF23Repaired.iff_of_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsInF23Repaired G ↔ IsInF23Repaired H :=
  ⟨IsInF23Repaired.of_iso e, IsInF23Repaired.of_iso e.symm⟩

lemma IsInF2.of_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (h : IsInF2 G) : IsInF2 H :=
  h.imp (IsInF21.of_iso e) fun h23 ↦ h23.imp (IsInF22.of_iso e) (IsInF23.of_iso e)

lemma IsInF2.iff_of_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsInF2 G ↔ IsInF2 H := ⟨IsInF2.of_iso e, IsInF2.of_iso e.symm⟩

lemma IsInF2Repaired.of_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (h : IsInF2Repaired G) : IsInF2Repaired H :=
  h.imp (IsInF21.of_iso e) fun h23 ↦ h23.imp (IsInF22.of_iso e) (IsInF23Repaired.of_iso e)

lemma IsInF2Repaired.iff_of_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsInF2Repaired G ↔ IsInF2Repaired H :=
  ⟨IsInF2Repaired.of_iso e, IsInF2Repaired.of_iso e.symm⟩

/-- The subfamily $\mathcal{H}_2^1 \subseteq \mathcal{H}_2$. -/
def IsInH21 (H : SimpleGraph V) : Prop :=
  ∃ x' y' z' : V, ∃ R₁' : Set V,
    x' ≠ y' ∧ x' ≠ z' ∧ y' ≠ z' ∧ Disjoint ({x', y', z'} : Set V) R₁' ∧
    {x', y', z'} ∪ R₁' = Set.univ ∧ R₁'.Nonempty ∧
    H.IsClique {x', y', z'} ∧ H.IsIndepSet R₁' ∧ (∀ r ∈ R₁', H.Adj y' r ∧ H.Adj z' r)

lemma isInH21_def (H : SimpleGraph V) :
    IsInH21 H =
      (∃ x' y' z' : V, ∃ R₁' : Set V,
        x' ≠ y' ∧ x' ≠ z' ∧ y' ≠ z' ∧ Disjoint ({x', y', z'} : Set V) R₁' ∧
        {x', y', z'} ∪ R₁' = Set.univ ∧ R₁'.Nonempty ∧
        H.IsClique {x', y', z'} ∧ H.IsIndepSet R₁' ∧
        (∀ r ∈ R₁', H.Adj y' r ∧ H.Adj z' r)) := by rfl

lemma IsInH21.of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (hG : IsInH21 G) :
    IsInH21 H := by
  rcases hG with ⟨x', y', z', R₁', hxy, hxz, hyz, hd, huniv, hne, hclq, hind, hR⟩
  refine ⟨e x', e y', e z', e '' R₁', e.injective.ne hxy, e.injective.ne hxz,
    e.injective.ne hyz, ?_, ?_, hne.image e, ?_, (iso_isIndepSet_image_iff e R₁').mpr hind, ?_⟩
  · simpa only [Set.image_insert_eq, Set.image_singleton] using
      (Set.disjoint_image_iff e.injective).mpr hd
  · have hu := iso_image_univ_sets e huniv
    simpa only [Set.image_union, Set.image_insert_eq, Set.image_singleton] using hu
  · simpa only [Set.image_insert_eq, Set.image_singleton] using
      (iso_isClique_image_iff e {x', y', z'}).mpr hclq
  · rintro _ ⟨r, hr, rfl⟩
    exact ⟨e.map_adj_iff.mpr (hR r hr).1, e.map_adj_iff.mpr (hR r hr).2⟩

/-- The subfamily $\mathcal{H}_2^2 \subseteq \mathcal{H}_2$. -/
def IsInH22 (H : SimpleGraph V) : Prop :=
  ∃ x' y' z' : V, ∃ L₁' R₁' : Set V,
    x' ≠ y' ∧ x' ≠ z' ∧ y' ≠ z' ∧ Disjoint L₁' R₁' ∧
    Disjoint ({x', y', z'} : Set V) L₁' ∧ Disjoint ({x', y', z'} : Set V) R₁' ∧
    {x', y', z'} ∪ R₁' ∪ L₁' = Set.univ ∧ R₁'.Nonempty ∧ L₁'.Nonempty ∧
    H.Adj y' x' ∧ H.Adj y' z' ∧ ¬ H.Adj x' z' ∧ H.IsIndepSet (L₁' ∪ R₁') ∧
    (∀ r ∈ R₁', H.Adj y' r) ∧ (∀ l ∈ L₁', ¬ H.Adj y' l) ∧ (∀ l ∈ L₁', H.Adj z' l)

lemma isInH22_def (H : SimpleGraph V) :
    IsInH22 H =
      (∃ x' y' z' : V, ∃ L₁' R₁' : Set V,
        x' ≠ y' ∧ x' ≠ z' ∧ y' ≠ z' ∧ Disjoint L₁' R₁' ∧
        Disjoint ({x', y', z'} : Set V) L₁' ∧ Disjoint ({x', y', z'} : Set V) R₁' ∧
        {x', y', z'} ∪ R₁' ∪ L₁' = Set.univ ∧ R₁'.Nonempty ∧ L₁'.Nonempty ∧
        H.Adj y' x' ∧ H.Adj y' z' ∧ ¬ H.Adj x' z' ∧ H.IsIndepSet (L₁' ∪ R₁') ∧
        (∀ r ∈ R₁', H.Adj y' r) ∧ (∀ l ∈ L₁', ¬ H.Adj y' l) ∧ (∀ l ∈ L₁', H.Adj z' l)) := by rfl

lemma IsInH22.of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (hG : IsInH22 G) :
    IsInH22 H := by
  rcases hG with ⟨x', y', z', L₁', R₁', hxy, hxz, hyz, hLR, hdL, hdR, huniv, hRne, hLne, hyx,
    hyz', hnxz, hind, hyR, hnyL, hzL⟩
  refine ⟨e x', e y', e z', e '' L₁', e '' R₁', e.injective.ne hxy, e.injective.ne hxz,
    e.injective.ne hyz, (Set.disjoint_image_iff e.injective).mpr hLR, ?_, ?_, ?_,
    hRne.image e, hLne.image e, e.map_adj_iff.mpr hyx, e.map_adj_iff.mpr hyz',
    by simpa [e.map_adj_iff] using hnxz, ?_, ?_, ?_, ?_⟩
  · simpa only [Set.image_insert_eq, Set.image_singleton] using
      (Set.disjoint_image_iff e.injective).mpr hdL
  · simpa only [Set.image_insert_eq, Set.image_singleton] using
      (Set.disjoint_image_iff e.injective).mpr hdR
  · have hu := iso_image_univ_sets e huniv
    simpa only [Set.image_union, Set.image_insert_eq, Set.image_singleton] using hu
  · rw [← Set.image_union]; exact (iso_isIndepSet_image_iff e _).mpr hind
  · rintro _ ⟨r, hr, rfl⟩; exact e.map_adj_iff.mpr (hyR r hr)
  · rintro _ ⟨l, hl, rfl⟩; simpa [e.map_adj_iff] using hnyL l hl
  · rintro _ ⟨l, hl, rfl⟩; exact e.map_adj_iff.mpr (hzL l hl)

/-- The subfamily $\mathcal{H}_2^3 \subseteq \mathcal{H}_2$. -/
def IsInH23 (H : SimpleGraph V) : Prop :=
  ∃ x' y' z' : V, ∃ L₁' R₁' R₂' W' : Set V,
    x' ≠ y' ∧ x' ≠ z' ∧ y' ≠ z' ∧
    Disjoint L₁' R₁' ∧ Disjoint L₁' R₂' ∧ Disjoint L₁' W' ∧
    Disjoint R₁' R₂' ∧ Disjoint R₁' W' ∧ Disjoint R₂' W' ∧
    Disjoint ({x', y', z'} : Set V) (L₁' ∪ R₁' ∪ R₂' ∪ W') ∧
    {x', y', z'} ∪ L₁' ∪ R₁' ∪ R₂' ∪ W' = Set.univ ∧ W'.Nonempty ∧
    H.IsIndepSet (L₁' ∪ R₁' ∪ R₂' ∪ W') ∧ ¬ H.Adj x' y' ∧ ¬ H.Adj x' z' ∧
    (∀ w ∈ W', H.Adj x' w) ∧ (∀ u ∈ L₁' ∪ R₁' ∪ R₂', ¬ H.Adj x' u) ∧
    (∀ u ∈ L₁' ∪ R₁' ∪ R₂', H.Adj y' u ∨ H.Adj z' u)

lemma isInH23_def (H : SimpleGraph V) :
    IsInH23 H =
      (∃ x' y' z' : V, ∃ L₁' R₁' R₂' W' : Set V,
        x' ≠ y' ∧ x' ≠ z' ∧ y' ≠ z' ∧
        Disjoint L₁' R₁' ∧ Disjoint L₁' R₂' ∧ Disjoint L₁' W' ∧
        Disjoint R₁' R₂' ∧ Disjoint R₁' W' ∧ Disjoint R₂' W' ∧
        Disjoint ({x', y', z'} : Set V) (L₁' ∪ R₁' ∪ R₂' ∪ W') ∧
        {x', y', z'} ∪ L₁' ∪ R₁' ∪ R₂' ∪ W' = Set.univ ∧ W'.Nonempty ∧
        H.IsIndepSet (L₁' ∪ R₁' ∪ R₂' ∪ W') ∧ ¬ H.Adj x' y' ∧ ¬ H.Adj x' z' ∧
        (∀ w ∈ W', H.Adj x' w) ∧ (∀ u ∈ L₁' ∪ R₁' ∪ R₂', ¬ H.Adj x' u) ∧
        (∀ u ∈ L₁' ∪ R₁' ∪ R₂', H.Adj y' u ∨ H.Adj z' u)) := by rfl

lemma IsInH23.of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (hG : IsInH23 G) :
    IsInH23 H := by
  rcases hG with ⟨x', y', z', L₁', R₁', R₂', W', hxy, hxz, hyz, d1, d2, d3, d4, d5, d6, dxyz,
    huniv, hWne, hind, hnxy, hnxz, hxW, hnx, hyz_u⟩
  refine ⟨e x', e y', e z', e '' L₁', e '' R₁', e '' R₂', e '' W', e.injective.ne hxy,
    e.injective.ne hxz, e.injective.ne hyz, (Set.disjoint_image_iff e.injective).mpr d1,
    (Set.disjoint_image_iff e.injective).mpr d2, (Set.disjoint_image_iff e.injective).mpr d3,
    (Set.disjoint_image_iff e.injective).mpr d4, (Set.disjoint_image_iff e.injective).mpr d5,
    (Set.disjoint_image_iff e.injective).mpr d6, ?_, ?_, hWne.image e, ?_,
    by simpa [e.map_adj_iff] using hnxy, by simpa [e.map_adj_iff] using hnxz, ?_, ?_, ?_⟩
  · simpa only [Set.image_union, Set.image_insert_eq, Set.image_singleton] using
      (Set.disjoint_image_iff e.injective).mpr dxyz
  · have hu := iso_image_univ_sets e huniv
    simpa only [Set.image_union, Set.image_insert_eq, Set.image_singleton] using hu
  · simpa only [← Set.image_union] using (iso_isIndepSet_image_iff e _).mpr hind
  · rintro _ ⟨w, hw, rfl⟩; exact e.map_adj_iff.mpr (hxW w hw)
  · intro u hu
    have hu' : u ∈ e '' (L₁' ∪ R₁' ∪ R₂') := by simpa only [Set.image_union] using hu
    rcases hu' with ⟨a, ha, rfl⟩
    simpa [e.map_adj_iff] using hnx a ha
  · intro u hu
    have hu' : u ∈ e '' (L₁' ∪ R₁' ∪ R₂') := by simpa only [Set.image_union] using hu
    rcases hu' with ⟨a, ha, rfl⟩
    simpa [e.map_adj_iff] using hyz_u a ha

/-- The graph family $\mathcal{H}_2 = \mathcal{H}_2^1 \cup \mathcal{H}_2^2 \cup \mathcal{H}_2^3$
of SC-graphs of graphs in $\mathcal{F}_2$. -/
def IsInH2 (H : SimpleGraph V) : Prop :=
  IsInH21 H ∨ IsInH22 H ∨ IsInH23 H

lemma isInH2_def (H : SimpleGraph V) :
    IsInH2 H = (IsInH21 H ∨ IsInH22 H ∨ IsInH23 H) := by rfl

lemma IsInH21.iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsInH21 G ↔ IsInH21 H := ⟨IsInH21.of_iso e, IsInH21.of_iso e.symm⟩

lemma IsInH22.iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsInH22 G ↔ IsInH22 H := ⟨IsInH22.of_iso e, IsInH22.of_iso e.symm⟩

lemma IsInH23.iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsInH23 G ↔ IsInH23 H := ⟨IsInH23.of_iso e, IsInH23.of_iso e.symm⟩

lemma IsInH2.of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (h : IsInH2 G) :
    IsInH2 H :=
  h.imp (IsInH21.of_iso e) fun h23 ↦ h23.imp (IsInH22.of_iso e) (IsInH23.of_iso e)

lemma IsInH2.iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsInH2 G ↔ IsInH2 H := ⟨IsInH2.of_iso e, IsInH2.of_iso e.symm⟩

end GraphFamilies

end Papers.arxiv_2304_07606
