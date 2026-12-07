module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maël Dumas, Anthony Perez, "An improved
   kernelization algorithm for Trivially Perfect Editing", arXiv:2306.16899v2,
   https://arxiv.org/abs/2306.16899. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.Cograph
public import PaperLib.Combinatorics.StructuralDecomposition.Twin
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Sym.Sym2

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Preliminaries and Structural Characterizations of Trivially Perfect Graphs

This module formalizes the core preliminaries from Section 2 of Dumas and Perez (2023),
*"An improved kernelization algorithm for Trivially Perfect Editing"* (`arXiv:2306.16899v2`):

* Trivially perfect graphs as `{P_4, C_4}`-free simple graphs (using `SimpleGraph.IsCograph` from
  `PaperLib` and `IsEmpty (cycleGraph 4 ↪g G)`).
* Neighborhoods, critical cliques, universal cliques, and nested families.
* `k`-editing, `k`-deletion, `k`-completion, and affected/unaffected vertices.
* Lemma 1 (`lem:TP_recons`): Maximal-clique reconstruction characterization of trivially perfect
  graphs.
* Definition 2 & Observation 1 (`obs:packing`): `r`-packings and size bound `r + (c - 1)`.
* Definition 3 (`def:am`) & Observation 2 (`obs:c4dam`): Anti-matchings and clique neighborhoods.
* Definition 4 (`def:blowup`) & Proposition 1 (`prop:blowup`): Graph blow-ups and closure of
  trivially perfect graphs under blow-ups at vertices with clique neighborhoods (and under
  true-twin clique cloning).
-/

public section

namespace Papers.arxiv_2306_16899

open SimpleGraph

universe u v

/-! ### Trivially perfect graphs and `{P_4, C_4}`-freeness -/

/-- A simple graph is *trivially perfect* iff it contains neither `P_4` (i.e. it is a cograph,
reusing `SimpleGraph.IsCograph`) nor `C_4` as an induced subgraph. -/
@[expose] def IsTriviallyPerfect {V : Type u} (G : SimpleGraph V) : Prop :=
  G.IsCograph ∧ IsEmpty (cycleGraph 4 ↪g G)

/-- Explicit 4-vertex characterization of `{P_4, C_4}`-free graphs. -/
@[expose] def IsP4C4Free {V : Type u} (G : SimpleGraph V) : Prop :=
  (∀ a b c d : V, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧
      ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b d)) ∧
  (∀ a b c d : V, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a ∧
      ¬ G.Adj a c ∧ ¬ G.Adj b d ∧ a ≠ c ∧ b ≠ d))

private def mkC4Embedding {V : Type u} {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : ¬ G.Adj a c) (hbd : ¬ G.Adj b d) (hne_ac : a ≠ c) (hne_bd : b ≠ d) :
    cycleGraph 4 ↪g G :=
  let f : Fin 4 → V := fun | 0 => a | 1 => b | 2 => c | 3 => d
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    by_contra hne
    have h01 := hab.ne; have h12 := hbc.ne; have h23 := hcd.ne; have h30 := hda.ne
    fin_cases i <;> fin_cases j <;> dsimp [f] at hij
    all_goals first | exact hne rfl | exact h01 hij | exact h01 hij.symm |
      exact h12 hij | exact h12 hij.symm | exact h23 hij | exact h23 hij.symm |
      exact h30 hij | exact h30 hij.symm | exact hne_ac hij | exact hne_ac hij.symm |
      exact hne_bd hij | exact hne_bd hij.symm
  have hrel (i j : Fin 4) : G.Adj (f i) (f j) ↔ (cycleGraph 4).Adj i j := by
    have hba := hab.symm; have hcb := hbc.symm; have hdc := hcd.symm; have had := hda.symm
    have hca : ¬ G.Adj c a := fun h ↦ hac h.symm
    have hdb : ¬ G.Adj d b := fun h ↦ hbd h.symm
    fin_cases i <;> fin_cases j <;> dsimp [f]
    · exact ⟨fun h ↦ (G.loopless.irrefl _ h).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ hab⟩
    · exact ⟨fun h ↦ (hac h).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ had⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ hba⟩
    · exact ⟨fun h ↦ (G.loopless.irrefl _ h).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ hbc⟩
    · exact ⟨fun h ↦ (hbd h).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ (hca h).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ hcb⟩
    · exact ⟨fun h ↦ (G.loopless.irrefl _ h).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ hcd⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ hda⟩
    · exact ⟨fun h ↦ (hdb h).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ hdc⟩
    · exact ⟨fun h ↦ (G.loopless.irrefl _ h).elim, fun h ↦ absurd h (by decide)⟩
  { toFun := f, inj' := hf_inj, map_rel_iff' := fun {i j} ↦ hrel i j }

/-- A graph is `C_4`-free iff it has no 4-tuple inducing a `C_4`. -/
theorem isEmpty_cycleGraph4_embedding_iff {V : Type u} {G : SimpleGraph V} :
    IsEmpty (cycleGraph 4 ↪g G) ↔
      ∀ a b c d : V, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a ∧
        ¬ G.Adj a c ∧ ¬ G.Adj b d ∧ a ≠ c ∧ b ≠ d) := by
  constructor
  · intro hempty a b c d ⟨hab, hbc, hcd, hda, hac, hbd, hne_ac, hne_bd⟩
    exact hempty.false (mkC4Embedding hab hbc hcd hda hac hbd hne_ac hne_bd)
  · intro hall
    refine ⟨fun e ↦ ?_⟩
    refine hall (e 0) (e 1) (e 2) (e 3) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact e.map_adj_iff.mpr (by decide)
    · exact e.map_adj_iff.mpr (by decide)
    · exact e.map_adj_iff.mpr (by decide)
    · exact e.map_adj_iff.mpr (by decide)
    · exact fun h ↦ absurd (e.map_adj_iff.mp h) (by decide)
    · exact fun h ↦ absurd (e.map_adj_iff.mp h) (by decide)
    · exact fun h ↦ absurd (e.injective h) (by decide)
    · exact fun h ↦ absurd (e.injective h) (by decide)

/-- A simple graph is trivially perfect iff it contains neither an induced `P_4` nor an
induced `C_4`. -/
theorem isTriviallyPerfect_iff_isP4C4Free {V : Type u} {G : SimpleGraph V} :
    IsTriviallyPerfect G ↔ IsP4C4Free G := by
  rw [IsTriviallyPerfect, isCograph_iff_forall_four, isEmpty_cycleGraph4_embedding_iff, IsP4C4Free]

/-- Induced embeddings into trivially perfect graphs preserve `IsTriviallyPerfect`. -/
theorem IsTriviallyPerfect.of_embedding {V : Type u} {W : Type v} {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G ↪g H) (hH : IsTriviallyPerfect H) : IsTriviallyPerfect G :=
  ⟨f.isCograph hH.1, ⟨fun e ↦ hH.2.false (f.comp e)⟩⟩

/-- Graph isomorphisms preserve `IsTriviallyPerfect`. -/
theorem Iso.isTriviallyPerfect_iff {V : Type u} {W : Type v} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : IsTriviallyPerfect G ↔ IsTriviallyPerfect H :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

/-- Induced subgraphs of trivially perfect graphs are trivially perfect. -/
theorem IsTriviallyPerfect.induce_set {V : Type u} {G : SimpleGraph V}
    (hG : IsTriviallyPerfect G) (S : Set V) : IsTriviallyPerfect (G.induce S) :=
  hG.of_embedding (Embedding.induce S)

/-- Complete graphs are trivially perfect. -/
theorem isTriviallyPerfect_top {V : Type u} : IsTriviallyPerfect (⊤ : SimpleGraph V) := by
  rw [isTriviallyPerfect_iff_isP4C4Free]
  refine ⟨fun a b c d ⟨_, _, hcd, hac, had, _⟩ ↦ ?_,
    fun a b c d ⟨_, _, _, _, hac, _, hne_ac, _⟩ ↦ hac hne_ac⟩
  by_cases h : a = c
  · subst h; exact had hcd
  · exact hac h

/-- Edgeless graphs are trivially perfect. -/
theorem isTriviallyPerfect_bot {V : Type u} : IsTriviallyPerfect (⊥ : SimpleGraph V) := by
  rw [isTriviallyPerfect_iff_isP4C4Free]
  exact ⟨fun _ _ _ _ ⟨h, _⟩ ↦ h, fun _ _ _ _ ⟨h, _⟩ ↦ h⟩

/-- Any graph whose vertex set is a clique is trivially perfect. -/
theorem isTriviallyPerfect_of_isClique {V : Type u} {G : SimpleGraph V}
    (h : G.IsClique Set.univ) : IsTriviallyPerfect G := by
  rw [isTriviallyPerfect_iff_isP4C4Free]
  refine ⟨fun a b c d ⟨_, _, hcd, hac, had, _⟩ ↦ ?_,
    fun a b c d ⟨_, _, _, _, hac, _, hne_ac, _⟩ ↦ hac (h (Set.mem_univ a) (Set.mem_univ c) hne_ac)⟩
  by_cases h1 : a = c
  · subst h1; exact had hcd
  · exact hac (h (Set.mem_univ a) (Set.mem_univ c) h1)

/-! ### Neighborhoods, universal vertices, critical cliques, and nested families -/

/-- Closed neighborhood `N_G[u] = {u} ∪ N_G(u)`. -/
@[expose] def closedNeighborSet {V : Type u} (G : SimpleGraph V) (u : V) : Set V :=
  insert u (G.neighborSet u)

theorem mem_closedNeighborSet {V : Type u} {G : SimpleGraph V} {u v : V} :
    v ∈ closedNeighborSet G u ↔ v = u ∨ G.Adj u v := Iff.rfl

/-- External neighborhood `N_G(S) = (⋃ u ∈ S, N_G(u)) \ S`. -/
@[expose] def setNeighborSet {V : Type u} (G : SimpleGraph V) (S : Set V) : Set V :=
  {v | v ∉ S ∧ ∃ u ∈ S, G.Adj u v}

theorem mem_setNeighborSet {V : Type u} {G : SimpleGraph V} {S : Set V} {v : V} :
    v ∈ setNeighborSet G S ↔ v ∉ S ∧ ∃ u ∈ S, G.Adj u v := Iff.rfl

/-- A vertex `u` is *universal* in `G` if it is adjacent to every other vertex (`N_G[u] = V`). -/
@[expose] def IsUniversal {V : Type u} (G : SimpleGraph V) (u : V) : Prop :=
  ∀ v : V, v ≠ u → G.Adj u v

/-- The *universal clique* of `G` is the set of all universal vertices of `G`. -/
@[expose] def universalClique {V : Type u} (G : SimpleGraph V) : Set V :=
  {u | IsUniversal G u}

theorem isClique_universalClique {V : Type u} (G : SimpleGraph V) :
    G.IsClique (universalClique G) :=
  fun _ hu _ _ hne ↦ hu _ hne.symm

/-- Every finite connected trivially perfect graph has a universal vertex (Wolk 1962). -/
theorem exists_universal_of_connected_isTriviallyPerfect {V : Type u} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hconn : G.Connected) (hG : IsTriviallyPerfect G) :
    ∃ u : V, IsUniversal G u := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hfree := isTriviallyPerfect_iff_isP4C4Free.mp hG
  let degFun (v : V) : ℕ := (Finset.univ.filter fun w : V ↦ G.Adj v w).card
  obtain ⟨u, -, humax⟩ := Finset.exists_max_image (Finset.univ : Finset V) degFun
    Finset.univ_nonempty
  by_contra hnot
  have hex_non : ∃ w : V, w ≠ u ∧ ¬ G.Adj u w := by
    by_contra! hall
    exact hnot ⟨u, hall⟩
  obtain ⟨w₀, hw₀ne, hw₀nadj⟩ := hex_non
  have hex_dist2 : ∃ y z : V, G.Adj u y ∧ G.Adj y z ∧ z ≠ u ∧ ¬ G.Adj u z := by
    obtain ⟨p⟩ := hconn u w₀
    let N : Set V := {x | x = u ∨ G.Adj u x}
    have huN : u ∈ N := Or.inl rfl
    have hw₀notN : w₀ ∉ N := fun h ↦ h.elim hw₀ne hw₀nadj
    obtain ⟨d, _, hdfst, hdsnd⟩ := p.exists_boundary_dart N huN hw₀notN
    rcases hdfst with rfl | hud
    · exact (hdsnd (Or.inr d.adj)).elim
    · exact ⟨d.fst, d.snd, hud, d.adj, fun h ↦ hdsnd (Or.inl h), fun h ↦ hdsnd (Or.inr h)⟩
  obtain ⟨y, z, huy, hyz, hzu, hnuz⟩ := hex_dist2
  have hsub_u : ∀ x : V, G.Adj u x → x = y ∨ G.Adj y x ∨ G.Adj z x := by
    intro x hux
    by_cases hxy : x = y
    · exact Or.inl hxy
    · by_cases hxay : G.Adj y x
      · exact Or.inr (Or.inl hxay)
      · by_cases hxaz : G.Adj z x
        · exact Or.inr (Or.inr hxaz)
        · exfalso
          exact hfree.1 x u y z
            ⟨hux.symm, huy, hyz, fun h ↦ hxay h.symm, fun h ↦ hxaz h.symm, hnuz⟩
  have hsub_or : ∃ x₀ : V, G.Adj u x₀ ∧ x₀ ≠ y ∧ ¬ G.Adj y x₀ := by
    by_contra! hall
    have hsub_set : (Finset.univ.filter fun v : V ↦ G.Adj u v).erase y ⊂
        (Finset.univ.filter fun v : V ↦ G.Adj y v).erase u := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
      · simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact ⟨fun hxu ↦ G.loopless.irrefl u (hxu ▸ hx.2), hall x hx.2 hx.1⟩
      · have hzmem : z ∈ (Finset.univ.filter fun v : V ↦ G.Adj y v).erase u := by
          simp [hzu, hyz]
        rw [← heq] at hzmem
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hzmem
        exact hnuz hzmem.2
    have hcard_lt := Finset.card_lt_card hsub_set
    have hy_mem : y ∈ Finset.univ.filter fun v : V ↦ G.Adj u v := by simp [huy]
    have hu_mem : u ∈ Finset.univ.filter fun v : V ↦ G.Adj y v := by simp [huy.symm]
    have h1 := Finset.card_erase_add_one hy_mem
    have h2 := Finset.card_erase_add_one hu_mem
    have hle : degFun y ≤ degFun u := humax y (Finset.mem_univ y)
    dsimp only [degFun] at hle
    omega
  obtain ⟨x₀, hux₀, hx₀y, hnyx₀⟩ := hsub_or
  have hx₀z : G.Adj z x₀ := by
    rcases hsub_u x₀ hux₀ with rfl | h | h
    · exact (hx₀y rfl).elim
    · exact (hnyx₀ h).elim
    · exact h
  exact hfree.2 u y z x₀ ⟨huy, hyz, hx₀z, hux₀.symm, hnuz, fun h ↦ hnyx₀ h,
    hzu.symm, hx₀y.symm⟩

/-- Reflexive true-twin equivalence relation: `u = v` or `u` and `v` are true twins
(equivalently `N_G[u] = N_G[v]`). -/
@[expose] def TrueTwinEq {V : Type u} (G : SimpleGraph V) (u v : V) : Prop :=
  closedNeighborSet G u = closedNeighborSet G v

theorem trueTwinEq_iff {V : Type u} {G : SimpleGraph V} {u v : V} :
    TrueTwinEq G u v ↔ u = v ∨ G.IsTrueTwin u v := by
  constructor
  · intro h
    by_cases huv : u = v
    · exact Or.inl huv
    · right
      have hv_in : v ∈ closedNeighborSet G u := h ▸ Or.inl rfl
      have hadj : G.Adj u v := hv_in.resolve_left (Ne.symm huv)
      refine ⟨hadj, fun w hwu hwv ↦ ?_⟩
      have hmem : w ∈ closedNeighborSet G u ↔ w ∈ closedNeighborSet G v := by rw [h]
      simpa [closedNeighborSet, hwu, hwv] using hmem
  · rintro (rfl | ⟨hadj, htw⟩)
    · rfl
    · ext w
      simp only [closedNeighborSet, Set.mem_insert_iff, mem_neighborSet]
      by_cases hwu : w = u
      · subst hwu; simp [hadj.symm]
      · by_cases hwv : w = v
        · subst hwv; simp [hadj]
        · simp [hwu, hwv, htw w hwu hwv]

/-- The critical clique of a vertex `u` is its closed-neighborhood equivalence class. -/
@[expose] def criticalCliqueOf {V : Type u} (G : SimpleGraph V) (u : V) : Set V :=
  {v | TrueTwinEq G u v}

theorem mem_criticalCliqueOf {V : Type u} {G : SimpleGraph V} {u v : V} :
    v ∈ criticalCliqueOf G u ↔ TrueTwinEq G u v := Iff.rfl

/-- A *critical clique* of `G` is a maximal set of true twins (nonempty equivalence class of
`TrueTwinEq G`). -/
@[expose] def IsCriticalClique {V : Type u} (G : SimpleGraph V) (K : Set V) : Prop :=
  K.Nonempty ∧ (∀ u ∈ K, ∀ v ∈ K, TrueTwinEq G u v) ∧
    ∀ u ∈ K, ∀ w, TrueTwinEq G u w → w ∈ K

theorem isCriticalClique_iff_exists_eq {V : Type u} {G : SimpleGraph V} {K : Set V} :
    IsCriticalClique G K ↔ ∃ u, K = criticalCliqueOf G u := by
  constructor
  · rintro ⟨⟨u, hu⟩, hpair, hmax⟩
    refine ⟨u, Set.ext fun w ↦ ⟨fun hw ↦ hpair u hu w hw, fun hw ↦ hmax u hu w hw⟩⟩
  · rintro ⟨u, rfl⟩
    exact ⟨⟨u, rfl⟩, fun _ hv _ hw ↦ hv.symm.trans hw, fun _ hv _ hvw ↦ hv.trans hvw⟩

theorem IsCriticalClique.isClique {V : Type u} {G : SimpleGraph V} {K : Set V}
    (hK : IsCriticalClique G K) : G.IsClique K := by
  intro u hu v hv hne
  exact ((trueTwinEq_iff.mp (hK.2.1 u hu v hv)).resolve_left hne).1

theorem IsCriticalClique.isModule {V : Type u} {G : SimpleGraph V} {K : Set V}
    (hK : IsCriticalClique G K) : G.IsModule K := by
  intro x hx u v hu hv
  rcases trueTwinEq_iff.mp (hK.2.1 u hu v hv) with rfl | htw
  · rfl
  · have hxu : x ≠ u := fun h ↦ hx (h ▸ hu)
    have hxv : x ≠ v := fun h ↦ hx (h ▸ hv)
    simpa [adj_comm] using htw.2 x hxu hxv

/-- A family `ℱ` of subsets of `U` is a *nested family* if any two members are comparable by
inclusion. -/
@[expose] def IsNestedFamily {U : Type u} (ℱ : Set (Set U)) : Prop :=
  ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ⊆ B ∨ B ⊆ A

/-! ### `k`-Editing, `k`-Deletion, `k`-Completion -/

/-- The edited graph `G △ F` obtained by toggling every non-diagonal pair in `F`. -/
@[expose] def editGraph {V : Type u} (G : SimpleGraph V) (F : Finset (Sym2 V)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (G.Adj u v ↔ s(u, v) ∉ F)
  symm.symm u v := by
    rintro ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rw [adj_comm, Sym2.eq_swap]
    exact h
  loopless.irrefl u h := h.1 rfl

@[simp]
theorem editGraph_adj {V : Type u} {G : SimpleGraph V} {F : Finset (Sym2 V)} {u v : V} :
    (editGraph G F).Adj u v ↔ u ≠ v ∧ (G.Adj u v ↔ s(u, v) ∉ F) := Iff.rfl

theorem editGraph_empty {V : Type u} (G : SimpleGraph V) : editGraph G ∅ = G := by
  ext u v
  simp only [editGraph_adj, Finset.notMem_empty, not_false_eq_true, iff_true]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩

/-- A `k`-editing of `G` into a trivially perfect graph is a set `F` of at most `k` unordered pairs
of distinct vertices such that `G △ F` is trivially perfect. -/
@[expose] def IsKEditing {V : Type u} (G : SimpleGraph V) (k : ℕ) (F : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ F, ¬ e.IsDiag) ∧ F.card ≤ k ∧ IsTriviallyPerfect (editGraph G F)

/-- A `k`-deletion of `G` into a trivially perfect graph only deletes existing edges of `G`. -/
@[expose] def IsKDeletion {V : Type u} (G : SimpleGraph V) (k : ℕ) (F : Finset (Sym2 V)) : Prop :=
  IsKEditing G k F ∧ ∀ e ∈ F, e ∈ G.edgeSet

/-- A `k`-completion of `G` into a trivially perfect graph only adds non-edges of `G`. -/
@[expose] def IsKCompletion {V : Type u} (G : SimpleGraph V) (k : ℕ) (F : Finset (Sym2 V)) : Prop :=
  IsKEditing G k F ∧ ∀ e ∈ F, e ∉ G.edgeSet

/-- `(G, k)` is a YES-instance of Trivially Perfect Editing. -/
@[expose] def HasKEditing {V : Type u} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ F : Finset (Sym2 V), IsKEditing G k F

/-- `(G, k)` is a YES-instance of Trivially Perfect Deletion. -/
@[expose] def HasKDeletion {V : Type u} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ F : Finset (Sym2 V), IsKDeletion G k F

/-- `(G, k)` is a YES-instance of Trivially Perfect Completion. -/
@[expose] def HasKCompletion {V : Type u} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ F : Finset (Sym2 V), IsKCompletion G k F

/-- A vertex `v` is *affected* by `F` if `v` belongs to some pair in `F`. -/
@[expose] def IsAffected {V : Type u} (F : Finset (Sym2 V)) (v : V) : Prop :=
  ∃ e ∈ F, v ∈ e

theorem isAffected_iff {V : Type u} {F : Finset (Sym2 V)} {v : V} :
    IsAffected F v ↔ ∃ e ∈ F, v ∈ e := Iff.rfl

theorem adj_editGraph_of_not_affected {V : Type u} {G : SimpleGraph V} {F : Finset (Sym2 V)}
    {u v : V} (hu : ¬ IsAffected F u) : (editGraph G F).Adj u v ↔ G.Adj u v := by
  have hnot : s(u, v) ∉ F := fun h ↦ hu ⟨s(u, v), h, Sym2.mem_mk_left u v⟩
  simp only [editGraph_adj, hnot, not_false_eq_true, iff_true]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩

/-- At most `2 * |F|` vertices are affected by an edit set `F`. -/
theorem card_affected_le {V : Type u} [Fintype V] [DecidableEq V] (F : Finset (Sym2 V)) :
    (Finset.univ.filter fun v ↦ ∃ e ∈ F, v ∈ e).card ≤ 2 * F.card := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert e s he ih =>
    rcases e with ⟨a, b⟩
    have hsub : (Finset.univ.filter fun v ↦ ∃ e' ∈ insert s(a, b) s, v ∈ e') ⊆
        insert a (insert b (Finset.univ.filter fun v ↦ ∃ e' ∈ s, v ∈ e')) := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hv ⊢
      rcases hv with ⟨e', rfl | hs, hve⟩
      · rcases Sym2.mem_iff.mp hve with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨e', hs, hve⟩)
    calc (Finset.univ.filter fun v ↦ ∃ e' ∈ insert s(a, b) s, v ∈ e').card
        ≤ (insert a (insert b (Finset.univ.filter fun v ↦ ∃ e' ∈ s, v ∈ e'))).card :=
          Finset.card_le_card hsub
      _ ≤ (insert b (Finset.univ.filter fun v ↦ ∃ e' ∈ s, v ∈ e')).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ (Finset.univ.filter fun v ↦ ∃ e' ∈ s, v ∈ e').card + 1 + 1 := by
          have := Finset.card_insert_le b (Finset.univ.filter fun v ↦ ∃ e' ∈ s, v ∈ e')
          omega
      _ ≤ 2 * (insert s(a, b) s).card := by
          rw [Finset.card_insert_of_notMem he]; omega

/-- Restricting a `k`-editing to an induced subgraph `G.induce S`. -/
theorem IsKEditing.induce {V : Type u} [Finite V] {G : SimpleGraph V} {k : ℕ}
    {F : Finset (Sym2 V)} (hF : IsKEditing G k F) (S : Set V) :
    ∃ F' : Finset (Sym2 S), IsKEditing (G.induce S) k F' ∧
      F'.map ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩ ⊆ F := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let emb : Sym2 S ↪ Sym2 V := ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  let F' : Finset (Sym2 S) := Finset.univ.filter fun e ↦ emb e ∈ F
  refine ⟨F', ⟨?_, ?_, ?_⟩, ?_⟩
  · intro e he
    have hm : emb e ∈ F := (Finset.mem_filter.mp he).2
    intro hdiag
    rcases e with ⟨a, b⟩
    rw [Sym2.mk_isDiag_iff] at hdiag
    subst hdiag
    exact hF.1 (emb s(a, a)) hm (by simp [emb])
  · calc F'.card = (F'.map emb).card := (Finset.card_map emb).symm
      _ ≤ F.card := Finset.card_le_card (fun x hx ↦ by
          rcases Finset.mem_map.mp hx with ⟨e, he, rfl⟩
          exact (Finset.mem_filter.mp he).2)
      _ ≤ k := hF.2.1
  · have heq : editGraph (G.induce S) F' = (editGraph G F).induce S := by
      ext u v
      simp only [editGraph_adj, induce_adj, F', Finset.mem_filter, Finset.mem_univ, true_and, emb,
        Function.Embedding.coeFn_mk]
      change (u ≠ v ∧ (G.Adj u.1 v.1 ↔ s(u.1, v.1) ∉ F)) ↔
        (u.1 ≠ v.1 ∧ (G.Adj u.1 v.1 ↔ s(u.1, v.1) ∉ F))
      exact ⟨fun ⟨hne, h⟩ ↦ ⟨Subtype.coe_ne_coe.mpr hne, h⟩,
        fun ⟨hne, h⟩ ↦ ⟨Subtype.coe_ne_coe.mp hne, h⟩⟩
    rw [heq]
    exact hF.2.2.induce_set S
  · intro x hx
    rcases Finset.mem_map.mp hx with ⟨e, he, rfl⟩
    exact (Finset.mem_filter.mp he).2

theorem HasKEditing.induce {V : Type u} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (h : HasKEditing G k) (S : Set V) : HasKEditing (G.induce S) k :=
  let ⟨_, hF⟩ := h
  let ⟨F', hF', _⟩ := hF.induce S
  ⟨F', hF'⟩

theorem HasKDeletion.induce {V : Type u} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (h : HasKDeletion G k) (S : Set V) : HasKDeletion (G.induce S) k := by
  obtain ⟨F, hF, hdel⟩ := h
  obtain ⟨F', hF', hsub⟩ := hF.induce S
  refine ⟨F', hF', fun e he ↦ ?_⟩
  have hm : Sym2.map Subtype.val e ∈ F := hsub (Finset.mem_map.mpr ⟨e, he, rfl⟩)
  rcases e with ⟨a, b⟩
  simpa using hdel s(a.1, b.1) hm

theorem HasKCompletion.induce {V : Type u} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (h : HasKCompletion G k) (S : Set V) : HasKCompletion (G.induce S) k := by
  obtain ⟨F, hF, hcomp⟩ := h
  obtain ⟨F', hF', hsub⟩ := hF.induce S
  refine ⟨F', hF', fun e he ↦ ?_⟩
  have hm : Sym2.map Subtype.val e ∈ F := hsub (Finset.mem_map.mpr ⟨e, he, rfl⟩)
  rcases e with ⟨a, b⟩
  simpa using hcomp s(a.1, b.1) hm

private theorem iso_map_editing {A B : Type u} {G₁ : SimpleGraph A} {G₂ : SimpleGraph B}
    (iso : G₁ ≃g G₂) {k : ℕ} {F : Finset (Sym2 A)} (hF : IsKEditing G₁ k F) :
    IsKEditing G₂ k (F.map ⟨Sym2.map iso, Sym2.map.injective iso.injective⟩) := by
  classical
  let emb : Sym2 A ↪ Sym2 B := ⟨Sym2.map iso, Sym2.map.injective iso.injective⟩
  refine ⟨?_, by simpa using hF.2.1, ?_⟩
  · intro x hx
    rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
    rcases a with ⟨u, v⟩
    intro hd
    change s(iso u, iso v).IsDiag at hd
    rw [Sym2.mk_isDiag_iff] at hd
    exact hF.1 s(u, v) ha (by rw [Sym2.mk_isDiag_iff]; exact iso.injective hd)
  · have iso' : editGraph G₁ F ≃g editGraph G₂ (F.map emb) :=
      { toEquiv := iso.toEquiv
        map_rel_iff' := fun {a b} ↦ by
          change (iso a ≠ iso b ∧ (G₂.Adj (iso a) (iso b) ↔ s(iso a, iso b) ∉ F.map emb)) ↔
            (a ≠ b ∧ (G₁.Adj a b ↔ s(a, b) ∉ F))
          have hinj : s(iso a, iso b) ∈ F.map emb ↔ s(a, b) ∈ F := by
            rw [Finset.mem_map]
            constructor
            · rintro ⟨x, hx, hxeq⟩
              have hx' : x = s(a, b) := Sym2.map.injective iso.injective hxeq
              exact hx' ▸ hx
            · intro h; exact ⟨s(a, b), h, rfl⟩
          rw [hinj, iso.map_rel_iff, iso.injective.ne_iff] }
    exact (Iso.isTriviallyPerfect_iff iso').mp hF.2.2

/-- Graph isomorphisms preserve `HasKEditing`, `HasKDeletion`, and `HasKCompletion`. -/
theorem Iso.hasKEditing_iff {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} : HasKEditing G k ↔ HasKEditing H k :=
  ⟨fun ⟨_, hF⟩ ↦ ⟨_, iso_map_editing e hF⟩, fun ⟨_, hF⟩ ↦ ⟨_, iso_map_editing e.symm hF⟩⟩

theorem Iso.hasKDeletion_iff {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} : HasKDeletion G k ↔ HasKDeletion H k := by
  have fwd : ∀ {A B : Type u} {G₁ : SimpleGraph A} {G₂ : SimpleGraph B},
      (G₁ ≃g G₂) → HasKDeletion G₁ k → HasKDeletion G₂ k := by
    intro A B G₁ G₂ iso ⟨F, hF, hdel⟩
    refine ⟨_, iso_map_editing iso hF, fun x hx ↦ ?_⟩
    rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
    rcases a with ⟨u, v⟩
    exact iso.map_rel_iff.mpr (hdel s(u, v) ha)
  exact ⟨fwd e, fwd e.symm⟩

theorem Iso.hasKCompletion_iff {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} : HasKCompletion G k ↔ HasKCompletion H k := by
  have fwd : ∀ {A B : Type u} {G₁ : SimpleGraph A} {G₂ : SimpleGraph B},
      (G₁ ≃g G₂) → HasKCompletion G₁ k → HasKCompletion G₂ k := by
    intro A B G₁ G₂ iso ⟨F, hF, hcomp⟩
    refine ⟨_, iso_map_editing iso hF, fun x hx ↦ ?_⟩
    rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
    rcases a with ⟨u, v⟩
    exact fun hadj ↦ hcomp s(u, v) ha (iso.map_rel_iff.mp hadj)
  exact ⟨fwd e, fwd e.symm⟩

/-! ### Lemma 1 (`lem:TP_recons`): Maximal-clique reconstruction -/

/-- **Lemma 1** (`lem:TP_recons`, [DPT23]): Let `S` be a maximal clique of `G`. Then `G` is
trivially perfect iff for every connected component `K` of `G \ S`:
(i) `G[S ∪ K]` is trivially perfect,
(ii) `{N_G(K)}` is a nested family, and
(iii) every `K` is a module of `G` (every vertex of `K` is adjacent to every vertex of `N_G(K)`). -/
theorem lem_TP_recons {V : Type u} (G : SimpleGraph V) (S : Set V)
    (hS : Maximal G.IsClique S) :
    IsTriviallyPerfect G ↔
      (∀ C : (G.induce Sᶜ).ConnectedComponent,
        IsTriviallyPerfect (G.induce (S ∪ Subtype.val '' C.supp))) ∧
      IsNestedFamily {N : Set V | ∃ C : (G.induce Sᶜ).ConnectedComponent,
        N = setNeighborSet G (Subtype.val '' C.supp)} ∧
      (∀ C : (G.induce Sᶜ).ConnectedComponent, G.IsModule (Subtype.val '' C.supp)) := by
  have hcomp_nbr_sub : ∀ C : (G.induce Sᶜ).ConnectedComponent,
      setNeighborSet G (Subtype.val '' C.supp) ⊆ S := by
    rintro C v ⟨hvnot, u, ⟨⟨u', hu'⟩, huC, rfl⟩, huv⟩
    by_contra hvS
    have hreach : (G.induce Sᶜ).Reachable ⟨u', hu'⟩ ⟨v, hvS⟩ := Adj.reachable huv
    exact hvnot ⟨⟨v, hvS⟩, (ConnectedComponent.eq.mpr hreach.symm).trans huC, rfl⟩
  have hcomp_no_cross : ∀ {C₁ C₂ : (G.induce Sᶜ).ConnectedComponent}, C₁ ≠ C₂ →
      ∀ x ∈ Subtype.val '' C₁.supp, ∀ y ∈ Subtype.val '' C₂.supp, ¬ G.Adj x y := by
    rintro C₁ C₂ hne x ⟨⟨x', hx'⟩, hx1, rfl⟩ y ⟨⟨y', hy'⟩, hy2, rfl⟩ hxy
    have hreach : (G.induce Sᶜ).Reachable ⟨x', hx'⟩ ⟨y', hy'⟩ := Adj.reachable hxy
    exact hne (hx1.symm.trans ((ConnectedComponent.eq.mpr hreach).trans hy2))
  have hmax_nonadj : ∀ x, x ∉ S → ∃ z ∈ S, ¬ G.Adj x z := by
    intro x hx
    by_contra h
    push Not at h
    have hcl : G.IsClique (insert x S) := by
      intro a ha b hb hab
      rcases ha with rfl | haS <;> rcases hb with rfl | hbS
      · exact (hab rfl).elim
      · exact h b hbS
      · exact (h a haS).symm
      · exact hS.prop haS hbS hab
    exact hx (hS.le_of_ge hcl (Set.subset_insert x S) (Set.mem_insert x S))
  constructor
  · intro hG
    have hfree := isTriviallyPerfect_iff_isP4C4Free.mp hG
    have hmod : ∀ C : (G.induce Sᶜ).ConnectedComponent, G.IsModule (Subtype.val '' C.supp) := by
      intro C
      rw [isModule_iff_forall_or_forall_not]
      intro v hv
      by_cases hvS : v ∈ S
      · by_contra hneither
        push Not at hneither
        obtain ⟨⟨x, ⟨⟨x', hx'⟩, hxC, rfl⟩, hvnx⟩, ⟨y, ⟨⟨y', hy'⟩, hyC, rfl⟩, hvy⟩⟩ := hneither
        have hreach : (G.induce Sᶜ).Reachable ⟨y', hy'⟩ ⟨x', hx'⟩ :=
          ConnectedComponent.exact (hyC.trans hxC.symm)
        obtain ⟨p⟩ := hreach
        let A : Set {w : V // w ∈ Sᶜ} := {w | G.Adj v w.1}
        have hyA : ⟨y', hy'⟩ ∈ A := hvy
        have hxnotA : ⟨x', hx'⟩ ∉ A := hvnx
        obtain ⟨d, _, hdfst, hdsnd⟩ := p.exists_boundary_dart A hyA hxnotA
        have ha_adj_v : G.Adj v d.fst.1 := hdfst
        have hb_nadj_v : ¬ G.Adj v d.snd.1 := hdsnd
        have hab : G.Adj d.fst.1 d.snd.1 := d.adj
        obtain ⟨z, hzS, haz⟩ := hmax_nonadj d.fst.1 d.fst.2
        have hzv : z ≠ v := fun h ↦ haz (h ▸ ha_adj_v.symm)
        have hvz : G.Adj v z := hS.prop hvS hzS hzv.symm
        by_cases hbz : G.Adj d.snd.1 z
        · exact hfree.2 d.snd.1 d.fst.1 v z
            ⟨hab.symm, ha_adj_v.symm, hvz, hbz.symm,
             fun h ↦ hb_nadj_v h.symm, haz,
             fun h ↦ d.snd.2 (h ▸ hvS), fun h ↦ d.fst.2 (h ▸ hzS)⟩
        · exact hfree.1 d.snd.1 d.fst.1 v z
            ⟨hab.symm, ha_adj_v.symm, hvz, fun h ↦ hb_nadj_v h.symm, hbz, haz⟩
      · right
        intro u hu huv
        exact hvS (hcomp_nbr_sub C ⟨hv, u, hu, huv.symm⟩)
    refine ⟨fun C ↦ hG.induce_set _, ?_, hmod⟩
    rintro _ ⟨C₁, rfl⟩ _ ⟨C₂, rfl⟩
    by_cases h12 : C₁ = C₂
    · subst h12; exact Or.inl Set.Subset.rfl
    · by_contra hnot
      push Not at hnot
      obtain ⟨hns1, hns2⟩ := hnot
      obtain ⟨u, hu1, hu2⟩ := Set.not_subset.mp hns1
      obtain ⟨v, hv2, hv1⟩ := Set.not_subset.mp hns2
      have huS : u ∈ S := hcomp_nbr_sub C₁ hu1
      have hvS : v ∈ S := hcomp_nbr_sub C₂ hv2
      have huv_ne : u ≠ v := fun h ↦ hu2 (h ▸ hv2)
      have huv : G.Adj u v := hS.prop huS hvS huv_ne
      obtain ⟨x, hxC1⟩ := C₁.nonempty_supp
      obtain ⟨y, hyC2⟩ := C₂.nonempty_supp
      have hx1 : x.1 ∈ Subtype.val '' C₁.supp := ⟨x, hxC1, rfl⟩
      have hy2 : y.1 ∈ Subtype.val '' C₂.supp := ⟨y, hyC2, rfl⟩
      have hunot1 : u ∉ Subtype.val '' C₁.supp := by rintro ⟨w, _, rfl⟩; exact w.2 huS
      have hvnot2 : v ∉ Subtype.val '' C₂.supp := by rintro ⟨w, _, rfl⟩; exact w.2 hvS
      have hux : G.Adj x.1 u := by
        obtain ⟨_, x₀, hx₀, hx₀u⟩ := hu1
        exact ((hmod C₁).adj_iff hunot1 hx₀ hx1).mp hx₀u.symm |>.symm
      have hvy : G.Adj v y.1 := by
        obtain ⟨_, y₀, hy₀, hy₀v⟩ := hv2
        exact ((hmod C₂).adj_iff hvnot2 hy₀ hy2).mp hy₀v.symm
      have hxv : ¬ G.Adj x.1 v := fun h ↦ hv1 ⟨by rintro ⟨w, _, rfl⟩; exact w.2 hvS, x.1, hx1, h⟩
      have huy : ¬ G.Adj u y.1 := fun h ↦
        hu2 ⟨by rintro ⟨w, _, rfl⟩; exact w.2 huS, y.1, hy2, h.symm⟩
      have hxy : ¬ G.Adj x.1 y.1 := hcomp_no_cross h12 x.1 hx1 y.1 hy2
      exact hfree.1 x.1 u v y.1 ⟨hux, huv, hvy, hxv, hxy, huy⟩
  · rintro ⟨hind, hnest, hmod⟩
    rw [isTriviallyPerfect_iff_isP4C4Free]
    have hmod_adj : ∀ (C : (G.induce Sᶜ).ConnectedComponent) {s x : V},
        s ∈ S → x ∈ Subtype.val '' C.supp →
        (G.Adj s x ↔ s ∈ setNeighborSet G (Subtype.val '' C.supp)) := by
      intro C s x hs hx
      have hsnot : s ∉ Subtype.val '' C.supp := by rintro ⟨w, _, rfl⟩; exact w.2 hs
      exact ⟨fun h ↦ ⟨hsnot, x, hx, h.symm⟩, fun ⟨_, u, hu, hus⟩ ↦
        ((hmod C).adj_iff hsnot hu hx).mp hus.symm⟩
    have hno_in_single : ∀ (C : (G.induce Sᶜ).ConnectedComponent) (a b c d : V),
        a ∈ S ∪ Subtype.val '' C.supp → b ∈ S ∪ Subtype.val '' C.supp →
        c ∈ S ∪ Subtype.val '' C.supp → d ∈ S ∪ Subtype.val '' C.supp →
        (¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b d)) ∧
        (¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a ∧
            ¬ G.Adj a c ∧ ¬ G.Adj b d ∧ a ≠ c ∧ b ≠ d)) := by
      intro C a b c d ha hb hc hd
      have hfreeC := isTriviallyPerfect_iff_isP4C4Free.mp (hind C)
      refine ⟨fun h ↦ hfreeC.1 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ h,
        fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ hfreeC.2 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩
          ⟨h1, h2, h3, h4, h5, h6, Subtype.coe_ne_coe.mp h7, Subtype.coe_ne_coe.mp h8⟩⟩
    have hsame_comp : ∀ {x y : V} (hx : x ∉ S) (hy : y ∉ S), G.Adj x y →
        (G.induce Sᶜ).connectedComponentMk ⟨x, hx⟩ = (G.induce Sᶜ).connectedComponentMk ⟨y, hy⟩ :=
      fun hx hy hxy ↦ ConnectedComponent.eq.mpr (Adj.reachable hxy)
    constructor
    · intro a b c d ⟨hab, hbc, hcd, hac, had, hbd⟩
      have hne_ac : a ≠ c := fun h ↦ by subst h; exact had hcd
      have hne_ad : a ≠ d := fun h ↦ by subst h; exact hac hcd.symm
      have hne_bd : b ≠ d := fun h ↦ by subst h; exact had hab
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
        by_cases hc : c ∈ S <;> by_cases hd : d ∈ S
      · exact hac (hS.prop ha hc hne_ac)
      · exact hac (hS.prop ha hc hne_ac)
      · exact had (hS.prop ha hd hne_ad)
      · let Cc := (G.induce Sᶜ).connectedComponentMk ⟨c, hc⟩
        have hdCc : d ∈ Subtype.val '' Cc.supp := ⟨⟨d, hd⟩, (hsame_comp hc hd hcd).symm, rfl⟩
        exact (hno_in_single Cc a b c d (Or.inl ha) (Or.inl hb)
          (Or.inr ⟨⟨c, hc⟩, rfl, rfl⟩) (Or.inr hdCc)).1 ⟨hab, hbc, hcd, hac, had, hbd⟩
      · exact hac (hS.prop ha hc hne_ac)
      · exact hac (hS.prop ha hc hne_ac)
      · exact had (hS.prop ha hd hne_ad)
      · let Cb := (G.induce Sᶜ).connectedComponentMk ⟨b, hb⟩
        have hcCb : c ∈ Subtype.val '' Cb.supp := ⟨⟨c, hc⟩, (hsame_comp hb hc hbc).symm, rfl⟩
        have hdCb : d ∈ Subtype.val '' Cb.supp :=
          ⟨⟨d, hd⟩, (hsame_comp hc hd hcd).symm.trans (hsame_comp hb hc hbc).symm, rfl⟩
        exact (hno_in_single Cb a b c d (Or.inl ha) (Or.inr ⟨⟨b, hb⟩, rfl, rfl⟩)
          (Or.inr hcCb) (Or.inr hdCb)).1 ⟨hab, hbc, hcd, hac, had, hbd⟩
      · exact hbd (hS.prop hb hd hne_bd)
      · let Ca := (G.induce Sᶜ).connectedComponentMk ⟨a, ha⟩
        let Cd := (G.induce Sᶜ).connectedComponentMk ⟨d, hd⟩
        have haCa : a ∈ Subtype.val '' Ca.supp := ⟨⟨a, ha⟩, rfl, rfl⟩
        have hdCd : d ∈ Subtype.val '' Cd.supp := ⟨⟨d, hd⟩, rfl, rfl⟩
        rcases hnest _ ⟨Ca, rfl⟩ _ ⟨Cd, rfl⟩ with hsub | hsub
        · exact hbd ((hmod_adj Cd hb hdCd).mpr (hsub ((hmod_adj Ca hb haCa).mp hab.symm)))
        · exact hac ((hmod_adj Ca hc haCa).mpr (hsub ((hmod_adj Cd hc hdCd).mp hcd))).symm
      · exact hbd (hS.prop hb hd hne_bd)
      · let Cc := (G.induce Sᶜ).connectedComponentMk ⟨c, hc⟩
        have hcCc : c ∈ Subtype.val '' Cc.supp := ⟨⟨c, hc⟩, rfl, rfl⟩
        have hdCc : d ∈ Subtype.val '' Cc.supp := ⟨⟨d, hd⟩, (hsame_comp hc hd hcd).symm, rfl⟩
        exact hbd ((hmod_adj Cc hb hdCc).mpr ((hmod_adj Cc hb hcCc).mp hbc))
      · let Ca := (G.induce Sᶜ).connectedComponentMk ⟨a, ha⟩
        have hbCa : b ∈ Subtype.val '' Ca.supp := ⟨⟨b, hb⟩, (hsame_comp ha hb hab).symm, rfl⟩
        exact (hno_in_single Ca a b c d (Or.inr ⟨⟨a, ha⟩, rfl, rfl⟩) (Or.inr hbCa)
          (Or.inl hc) (Or.inl hd)).1 ⟨hab, hbc, hcd, hac, had, hbd⟩
      · let Ca := (G.induce Sᶜ).connectedComponentMk ⟨a, ha⟩
        have haCa : a ∈ Subtype.val '' Ca.supp := ⟨⟨a, ha⟩, rfl, rfl⟩
        have hbCa : b ∈ Subtype.val '' Ca.supp := ⟨⟨b, hb⟩, (hsame_comp ha hb hab).symm, rfl⟩
        exact hac ((hmod_adj Ca hc haCa).mpr ((hmod_adj Ca hc hbCa).mp hbc.symm)).symm
      · let Ca := (G.induce Sᶜ).connectedComponentMk ⟨a, ha⟩
        have hbCa : b ∈ Subtype.val '' Ca.supp := ⟨⟨b, hb⟩, (hsame_comp ha hb hab).symm, rfl⟩
        have hcCa : c ∈ Subtype.val '' Ca.supp :=
          ⟨⟨c, hc⟩, (hsame_comp hb hc hbc).symm.trans (hsame_comp ha hb hab).symm, rfl⟩
        exact (hno_in_single Ca a b c d (Or.inr ⟨⟨a, ha⟩, rfl, rfl⟩) (Or.inr hbCa)
          (Or.inr hcCa) (Or.inl hd)).1 ⟨hab, hbc, hcd, hac, had, hbd⟩
      · let Ca := (G.induce Sᶜ).connectedComponentMk ⟨a, ha⟩
        have hbCa : b ∈ Subtype.val '' Ca.supp := ⟨⟨b, hb⟩, (hsame_comp ha hb hab).symm, rfl⟩
        have hcCa : c ∈ Subtype.val '' Ca.supp :=
          ⟨⟨c, hc⟩, (hsame_comp hb hc hbc).symm.trans (hsame_comp ha hb hab).symm, rfl⟩
        have hdCa : d ∈ Subtype.val '' Ca.supp :=
          ⟨⟨d, hd⟩, (hsame_comp hc hd hcd).symm.trans
            ((hsame_comp hb hc hbc).symm.trans (hsame_comp ha hb hab).symm), rfl⟩
        exact (hno_in_single Ca a b c d (Or.inr ⟨⟨a, ha⟩, rfl, rfl⟩) (Or.inr hbCa)
          (Or.inr hcCa) (Or.inr hdCa)).1 ⟨hab, hbc, hcd, hac, had, hbd⟩
    · intro a b c d ⟨hab, hbc, hcd, hda, hac, hbd, hne_ac, hne_bd⟩
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
        by_cases hc : c ∈ S <;> by_cases hd : d ∈ S
      · exact hac (hS.prop ha hc hne_ac)
      · exact hac (hS.prop ha hc hne_ac)
      · exact hbd (hS.prop hb hd hne_bd)
      · let Cc := (G.induce Sᶜ).connectedComponentMk ⟨c, hc⟩
        have hdCc : d ∈ Subtype.val '' Cc.supp := ⟨⟨d, hd⟩, (hsame_comp hc hd hcd).symm, rfl⟩
        exact (hno_in_single Cc a b c d (Or.inl ha) (Or.inl hb) (Or.inr ⟨⟨c, hc⟩, rfl, rfl⟩)
          (Or.inr hdCc)).2 ⟨hab, hbc, hcd, hda, hac, hbd, hne_ac, hne_bd⟩
      · exact hac (hS.prop ha hc hne_ac)
      · exact hac (hS.prop ha hc hne_ac)
      · let Cb := (G.induce Sᶜ).connectedComponentMk ⟨b, hb⟩
        have hcCb : c ∈ Subtype.val '' Cb.supp := ⟨⟨c, hc⟩, (hsame_comp hb hc hbc).symm, rfl⟩
        exact (hno_in_single Cb a b c d (Or.inl ha) (Or.inr ⟨⟨b, hb⟩, rfl, rfl⟩) (Or.inr hcCb)
          (Or.inl hd)).2 ⟨hab, hbc, hcd, hda, hac, hbd, hne_ac, hne_bd⟩
      · let Cb := (G.induce Sᶜ).connectedComponentMk ⟨b, hb⟩
        have hcCb : c ∈ Subtype.val '' Cb.supp := ⟨⟨c, hc⟩, (hsame_comp hb hc hbc).symm, rfl⟩
        have hdCb : d ∈ Subtype.val '' Cb.supp :=
          ⟨⟨d, hd⟩, (hsame_comp hc hd hcd).symm.trans (hsame_comp hb hc hbc).symm, rfl⟩
        exact (hno_in_single Cb a b c d (Or.inl ha) (Or.inr ⟨⟨b, hb⟩, rfl, rfl⟩) (Or.inr hcCb)
          (Or.inr hdCb)).2 ⟨hab, hbc, hcd, hda, hac, hbd, hne_ac, hne_bd⟩
      · exact hbd (hS.prop hb hd hne_bd)
      · let Ca := (G.induce Sᶜ).connectedComponentMk ⟨a, ha⟩
        have hdCa : d ∈ Subtype.val '' Ca.supp := ⟨⟨d, hd⟩, (hsame_comp ha hd hda.symm).symm, rfl⟩
        exact (hno_in_single Ca a b c d (Or.inr ⟨⟨a, ha⟩, rfl, rfl⟩) (Or.inl hb) (Or.inl hc)
          (Or.inr hdCa)).2 ⟨hab, hbc, hcd, hda, hac, hbd, hne_ac, hne_bd⟩
      · exact hbd (hS.prop hb hd hne_bd)
      · let Ca := (G.induce Sᶜ).connectedComponentMk ⟨a, ha⟩
        have hdCa : d ∈ Subtype.val '' Ca.supp := ⟨⟨d, hd⟩, (hsame_comp ha hd hda.symm).symm, rfl⟩
        have hcCa : c ∈ Subtype.val '' Ca.supp :=
          ⟨⟨c, hc⟩, (hsame_comp hd hc hcd.symm).symm.trans (hsame_comp ha hd hda.symm).symm, rfl⟩
        exact (hno_in_single Ca a b c d (Or.inr ⟨⟨a, ha⟩, rfl, rfl⟩) (Or.inl hb) (Or.inr hcCa)
          (Or.inr hdCa)).2 ⟨hab, hbc, hcd, hda, hac, hbd, hne_ac, hne_bd⟩
      · let Ca := (G.induce Sᶜ).connectedComponentMk ⟨a, ha⟩
        have hbCa : b ∈ Subtype.val '' Ca.supp := ⟨⟨b, hb⟩, (hsame_comp ha hb hab).symm, rfl⟩
        exact (hno_in_single Ca a b c d (Or.inr ⟨⟨a, ha⟩, rfl, rfl⟩) (Or.inr hbCa) (Or.inl hc)
          (Or.inl hd)).2 ⟨hab, hbc, hcd, hda, hac, hbd, hne_ac, hne_bd⟩
      · let Ca := (G.induce Sᶜ).connectedComponentMk ⟨a, ha⟩
        have hbCa : b ∈ Subtype.val '' Ca.supp := ⟨⟨b, hb⟩, (hsame_comp ha hb hab).symm, rfl⟩
        have hdCa : d ∈ Subtype.val '' Ca.supp := ⟨⟨d, hd⟩, (hsame_comp ha hd hda.symm).symm, rfl⟩
        exact (hno_in_single Ca a b c d (Or.inr ⟨⟨a, ha⟩, rfl, rfl⟩) (Or.inr hbCa) (Or.inl hc)
          (Or.inr hdCa)).2 ⟨hab, hbc, hcd, hda, hac, hbd, hne_ac, hne_bd⟩
      · let Ca := (G.induce Sᶜ).connectedComponentMk ⟨a, ha⟩
        have hbCa : b ∈ Subtype.val '' Ca.supp := ⟨⟨b, hb⟩, (hsame_comp ha hb hab).symm, rfl⟩
        have hcCa : c ∈ Subtype.val '' Ca.supp :=
          ⟨⟨c, hc⟩, (hsame_comp hb hc hbc).symm.trans (hsame_comp ha hb hab).symm, rfl⟩
        exact (hno_in_single Ca a b c d (Or.inr ⟨⟨a, ha⟩, rfl, rfl⟩) (Or.inr hbCa) (Or.inr hcCa)
          (Or.inl hd)).2 ⟨hab, hbc, hcd, hda, hac, hbd, hne_ac, hne_bd⟩
      · let Ca := (G.induce Sᶜ).connectedComponentMk ⟨a, ha⟩
        have hbCa : b ∈ Subtype.val '' Ca.supp := ⟨⟨b, hb⟩, (hsame_comp ha hb hab).symm, rfl⟩
        have hcCa : c ∈ Subtype.val '' Ca.supp :=
          ⟨⟨c, hc⟩, (hsame_comp hb hc hbc).symm.trans (hsame_comp ha hb hab).symm, rfl⟩
        have hdCa : d ∈ Subtype.val '' Ca.supp := ⟨⟨d, hd⟩, (hsame_comp ha hd hda.symm).symm, rfl⟩
        exact (hno_in_single Ca a b c d (Or.inr ⟨⟨a, ha⟩, rfl, rfl⟩) (Or.inr hbCa) (Or.inr hcCa)
          (Or.inr hdCa)).2 ⟨hab, hbc, hcd, hda, hac, hbd, hne_ac, hne_bd⟩

/-! ### Definition 2 & Observation 1 (`obs:packing`): `r`-Packings -/

/-- **Definition 2** (`r`-packing): For an ordered collection `S` of finite subsets of `V`,
a prefix of length `p` is an `r`-packing if `1 ≤ p ≤ S.length`, the total size of the first `p`
sets is at least `r`, and this total size is minimal among all prefixes with total size at least
`r`. -/
@[expose] def IsRPacking {V : Type u} (S : List (Finset V)) (r p : ℕ) : Prop :=
  1 ≤ p ∧ p ≤ S.length ∧ r ≤ ((S.take p).map Finset.card).sum ∧
    ∀ p', 1 ≤ p' → p' ≤ S.length → r ≤ ((S.take p').map Finset.card).sum →
      ((S.take p).map Finset.card).sum ≤ ((S.take p').map Finset.card).sum

private theorem list_sum_take_succ (l : List ℕ) {p : ℕ} (hp : p < l.length) :
    (l.take (p + 1)).sum = (l.take p).sum + l[p] := by
  induction l generalizing p with
  | nil => simp at hp
  | cons a t ih =>
    cases p with
    | zero => simp
    | succ q =>
      simp only [List.take_succ_cons, List.sum_cons, List.getElem_cons_succ]
      rw [ih (Nat.lt_of_succ_lt_succ hp), Nat.add_assoc]

/-- **Observation 1** (`obs:packing`): If every set in `S` has size at most `c > 0`, `r > 0`,
and `p` gives an `r`-packing of `S`, then the total size of the packing is at most `r + (c - 1)`. -/
theorem obs_packing {V : Type u} {S : List (Finset V)} {r c p : ℕ} (hr : 1 ≤ r) (hc : 1 ≤ c)
    (hbound : ∀ C ∈ S, C.card ≤ c) (hpack : IsRPacking S r p) :
    ((S.take p).map Finset.card).sum ≤ r + (c - 1) := by
  classical
  have hex : ∃ p' ≤ S.length, 1 ≤ p' ∧ r ≤ ((S.take p').map Finset.card).sum :=
    ⟨p, hpack.2.1, hpack.1, hpack.2.2.1⟩
  let q := Nat.find hex
  have hq_spec := Nat.find_spec hex
  have hq_le : q ≤ S.length := hq_spec.1
  have hq_pos : 1 ≤ q := hq_spec.2.1
  have hq_ge : r ≤ ((S.take q).map Finset.card).sum := hq_spec.2.2
  have hp_le_q : ((S.take p).map Finset.card).sum ≤ ((S.take q).map Finset.card).sum :=
    hpack.2.2.2 q hq_pos hq_le hq_ge
  have hprev : ((S.take (q - 1)).map Finset.card).sum ≤ r - 1 := by
    by_cases hq1 : q = 1
    · rw [hq1]; simp
    · have hq1_pos : 1 ≤ q - 1 := by omega
      have hq1_lt : q - 1 < q := by omega
      have hnot := Nat.find_min hex hq1_lt
      push Not at hnot
      have hlt := hnot (by omega) hq1_pos
      omega
  have hq_sub : q - 1 < (S.map Finset.card).length := by simp; omega
  have hsum : ((S.take q).map Finset.card).sum =
      ((S.take (q - 1)).map Finset.card).sum + (S[q - 1]'(by omega)).card := by
    have h1 : (S.take q).map Finset.card = (S.map Finset.card).take ((q - 1) + 1) := by
      rw [List.map_take, Nat.sub_add_cancel hq_pos]
    rw [h1, list_sum_take_succ _ hq_sub, ← List.map_take]
    simp
  have hlast : (S[q - 1]'(by omega)).card ≤ c := hbound _ (List.getElem_mem _)
  omega

/-- Existence of an `r`-packing whenever `r ≥ 1` and the total size is at least `r`. -/
theorem exists_isRPacking {V : Type u} {S : List (Finset V)} {r : ℕ} (hr : 1 ≤ r)
    (htot : r ≤ (S.map Finset.card).sum) : ∃ p, IsRPacking S r p := by
  classical
  have hSpos : 1 ≤ S.length := by
    cases S with
    | nil => simp at htot; omega
    | cons _ _ => simp
  have hex : ∃ p ≤ S.length, 1 ≤ p ∧ r ≤ ((S.take p).map Finset.card).sum :=
    ⟨S.length, le_rfl, hSpos, by simpa using htot⟩
  let p := Nat.find hex
  have hp := Nat.find_spec hex
  refine ⟨p, hp.2.1, hp.1, hp.2.2, fun p' hp1 hple hpr ↦ ?_⟩
  have hple' : p ≤ p' := Nat.find_min' hex ⟨hple, hp1, hpr⟩
  have hmono : ∀ a b, a ≤ b → ((S.take a).map Finset.card).sum ≤
      ((S.take b).map Finset.card).sum := by
    intro a b hab
    have hpre : (S.take a).map Finset.card <+: (S.take b).map Finset.card :=
      (List.take_prefix_take_left hab).map Finset.card
    obtain ⟨t, ht⟩ := hpre
    rw [← ht, List.sum_append]
    exact Nat.le_add_right _ _
  exact hmono p p' hple'

/-! ### Definition 3 (`def:am`) & Observation 2 (`obs:c4dam`): Anti-matchings -/

/-- **Definition 3** (`def:am`): An *anti-matching* of `G` is a set `D` of pairwise disjoint
non-edges of `G`. -/
@[expose] def IsAntiMatching {V : Type u} (G : SimpleGraph V) (D : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ D, ¬ e.IsDiag ∧ e ∉ G.edgeSet) ∧
    (D : Set (Sym2 V)).Pairwise fun e₁ e₂ ↦ ∀ v : V, v ∈ e₁ → v ∉ e₂

/-- The set `V(D)` of vertices covered by an anti-matching `D`. -/
@[expose] def antiMatchingVerts {V : Type u} [DecidableEq V] (D : Finset (Sym2 V)) : Finset V :=
  D.biUnion fun e ↦ e.toFinset

theorem mem_antiMatchingVerts {V : Type u} [DecidableEq V] {D : Finset (Sym2 V)} {v : V} :
    v ∈ antiMatchingVerts D ↔ ∃ e ∈ D, v ∈ e := by
  simp [antiMatchingVerts]

/-- Every anti-matching `D` covers exactly `2 * |D|` vertices. -/
theorem card_antiMatchingVerts {V : Type u} [DecidableEq V] {G : SimpleGraph V}
    {D : Finset (Sym2 V)} (hD : IsAntiMatching G D) :
    (antiMatchingVerts D).card = 2 * D.card := by
  rw [antiMatchingVerts, Finset.card_biUnion]
  · calc ∑ e ∈ D, e.toFinset.card
        = ∑ e ∈ D, 2 := Finset.sum_congr rfl fun e he ↦ by
            rcases e with ⟨a, b⟩
            have hne : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using (hD.1 s(a, b) he).1
            rw [Sym2.toFinset_mk_eq, Finset.card_pair hne]
      _ = 2 * D.card := by simp [Nat.mul_comm]
  · intro e₁ he₁ e₂ he₂ hne
    change Disjoint e₁.toFinset e₂.toFinset
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    exact hD.2 he₁ he₂ hne v (Sym2.mem_toFinset.mp hv₁) (Sym2.mem_toFinset.mp hv₂)

/-- **Observation 2** (`obs:c4dam`): If `M` is a module of `G` containing a `(k + 1)`-sized
anti-matching and `F` is a `k`-editing of `G`, then `N_G(M)` is a clique in `H = G △ F`. -/
theorem obs_c4dam {V : Type u} {G : SimpleGraph V} {k : ℕ}
    {M : Set V} {D : Finset (Sym2 V)} {F : Finset (Sym2 V)}
    (hM : G.IsModule M) (hD : IsAntiMatching G D)
    (hDM : ∀ e ∈ D, ∀ v ∈ e, v ∈ M) (hDcard : k + 1 ≤ D.card) (hF : IsKEditing G k F) :
    (editGraph G F).IsClique (setNeighborSet G M) := by
  classical
  intro u hu v hv huv_ne
  by_contra hnadj
  let bad (e : Sym2 V) : Prop :=
    e ∈ F ∨ ∃ f ∈ F, (∃ x ∈ e, x ∈ f) ∧ (∃ y ∉ M, y ∈ f)
  have huniq : ∀ f ∈ F, ∀ e₁ ∈ D, ∀ e₂ ∈ D,
      (f = e₁ ∨ ((∃ x ∈ e₁, x ∈ f) ∧ (∃ y ∉ M, y ∈ f))) →
      (f = e₂ ∨ ((∃ x ∈ e₂, x ∈ f) ∧ (∃ y ∉ M, y ∈ f))) → e₁ = e₂ := by
    intro f _ e₁ he₁ e₂ he₂ h1 h2
    by_contra hne
    rcases h1 with heq1 | ⟨⟨x₁, hx₁e, hx₁f⟩, ⟨y₁, hy₁M, hy₁f⟩⟩
    · rcases h2 with heq2 | ⟨⟨x₂, hx₂e, hx₂f⟩, ⟨y₂, hy₂M, hy₂f⟩⟩
      · exact hne (heq1.symm.trans heq2)
      · exact hy₂M (hDM e₁ he₁ y₂ (heq1 ▸ hy₂f))
    · rcases h2 with heq2 | ⟨⟨x₂, hx₂e, hx₂f⟩, ⟨y₂, hy₂M, hy₂f⟩⟩
      · exact hy₁M (hDM e₂ he₂ y₁ (heq2 ▸ hy₁f))
      · have hdisj : x₁ ≠ x₂ := fun h ↦ hD.2 he₁ he₂ hne x₁ hx₁e (h ▸ hx₂e)
        rcases f with ⟨a, b⟩
        have hxy1 : x₁ ≠ y₁ := fun h ↦ hy₁M (h ▸ hDM e₁ he₁ x₁ hx₁e)
        have hxy2 : x₂ ≠ y₁ := fun h ↦ hy₁M (h ▸ hDM e₂ he₂ x₂ hx₂e)
        simp only [Sym2.mem_iff] at hx₁f hy₁f hx₂f
        rcases hx₁f with rfl | rfl <;> rcases hy₁f with hya | hyb <;> rcases hx₂f with hxa | hxb
        all_goals first | exact hxy1 hya.symm | exact hxy1 hyb.symm |
          exact hdisj hxa.symm | exact hdisj hxb.symm |
          exact hxy2 (hxa.trans hya.symm) | exact hxy2 (hxb.trans hyb.symm)
  have hex_good : ∃ e ∈ D, ¬ bad e := by
    by_contra hall
    push Not at hall
    have hbad_mem : ∀ e ∈ D, ∃ f ∈ F, f = e ∨ ((∃ x ∈ e, x ∈ f) ∧ (∃ y ∉ M, y ∈ f)) := by
      intro e he
      rcases hall e he with heF | ⟨f, hf, h1, h2⟩
      · exact ⟨e, heF, Or.inl rfl⟩
      · exact ⟨f, hf, Or.inr ⟨h1, h2⟩⟩
    choose φ hφF hφrel using fun e (he : e ∈ D) ↦ hbad_mem e he
    have hcard_le : D.card ≤ F.card := by
      refine Finset.card_le_card_of_injOn (fun e ↦ if he : e ∈ D then φ e he else e) ?_ ?_
      · intro e he
        have he' : e ∈ D := Finset.mem_coe.mp he
        simp only [he', ↓reduceDIte]
        exact Finset.mem_coe.mpr (hφF e he')
      · intro e₁ he₁ e₂ he₂ heq
        have he₁' : e₁ ∈ D := Finset.mem_coe.mp he₁
        have he₂' : e₂ ∈ D := Finset.mem_coe.mp he₂
        simp only [he₁', he₂', ↓reduceDIte] at heq
        exact huniq (φ e₁ he₁') (hφF e₁ he₁') e₁ he₁' e₂ he₂'
          (hφrel e₁ he₁') (heq ▸ hφrel e₂ he₂')
    have hFk : F.card ≤ k := hF.2.1
    omega
  obtain ⟨e, heD, hgood⟩ := hex_good
  rcases e with ⟨a, b⟩
  have hab_ne : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using (hD.1 s(a, b) heD).1
  have hab_nG : ¬ G.Adj a b := (hD.1 s(a, b) heD).2
  have haM : a ∈ M := hDM s(a, b) heD a (Sym2.mem_mk_left a b)
  have hbM : b ∈ M := hDM s(a, b) heD b (Sym2.mem_mk_right a b)
  have hab_nF : s(a, b) ∉ F := fun h ↦ hgood (Or.inl h)
  have hcross_nF : ∀ x ∈ ({a, b} : Set V), ∀ y, y ∉ M → s(x, y) ∉ F := by
    intro x hx y hy hmem
    refine hgood (Or.inr ⟨s(x, y), hmem, ⟨x, ?_, Sym2.mem_mk_left x y⟩,
      ⟨y, hy, Sym2.mem_mk_right x y⟩⟩)
    rcases hx with hxa | hxb
    · rw [hxa]; exact Sym2.mem_mk_left a b
    · rw [hxb]; exact Sym2.mem_mk_right a b
  have hadj_cross : ∀ x ∈ ({a, b} : Set V), ∀ y ∈ setNeighborSet G M, (editGraph G F).Adj x y := by
    intro x hx y ⟨hyM, w, hwM, hwy⟩
    have hxM : x ∈ M := by rcases hx with rfl | rfl <;> assumption
    have hxyG : G.Adj x y := ((hM.adj_iff hyM hwM hxM).mp hwy.symm).symm
    exact ⟨hxyG.ne, by simp [hxyG, hcross_nF x hx y hyM]⟩
  have hab_nH : ¬ (editGraph G F).Adj a b := by simp [hab_nG, hab_nF]
  have hfree := isTriviallyPerfect_iff_isP4C4Free.mp hF.2.2
  exact hfree.2 a u b v
    ⟨hadj_cross a (Or.inl rfl) u hu, (hadj_cross b (Or.inr rfl) u hu).symm,
     hadj_cross b (Or.inr rfl) v hv, (hadj_cross a (Or.inl rfl) v hv).symm,
     hab_nH, hnadj, hab_ne, huv_ne⟩

/-! ### Definition 4 (`def:blowup`) & Proposition 1 (`prop:blowup`): Blow-ups -/

/-- **Definition 4** (`def:blowup`): The blow-up `G(u → H)` obtained by replacing vertex `u` in `G`
by the graph `H`, connecting every vertex of `H` to `N_G(u)`. -/
@[expose] def blowup {V : Type u} {W : Type v} (G : SimpleGraph V) (H : SimpleGraph W) (u : V) :
    SimpleGraph ({x : V // x ≠ u} ⊕ W) where
  Adj
    | .inl x, .inl y => G.Adj x.1 y.1
    | .inr a, .inr b => H.Adj a b
    | .inl x, .inr _ => G.Adj x.1 u
    | .inr _, .inl y => G.Adj u y.1
  symm.symm
    | .inl _, .inl _ => G.adj_symm
    | .inr _, .inr _ => H.adj_symm
    | .inl _, .inr _ => G.adj_symm
    | .inr _, .inl _ => G.adj_symm
  loopless.irrefl
    | .inl x => G.loopless.irrefl x.1
    | .inr a => H.loopless.irrefl a

@[simp] theorem blowup_adj_inl_inl {V : Type u} {W : Type v} {G : SimpleGraph V}
    {H : SimpleGraph W} {u : V} {x y : {x : V // x ≠ u}} :
    (blowup G H u).Adj (.inl x) (.inl y) ↔ G.Adj x.1 y.1 := Iff.rfl

@[simp] theorem blowup_adj_inr_inr {V : Type u} {W : Type v} {G : SimpleGraph V}
    {H : SimpleGraph W} {u : V} {a b : W} :
    (blowup G H u).Adj (.inr a) (.inr b) ↔ H.Adj a b := Iff.rfl

@[simp] theorem blowup_adj_inl_inr {V : Type u} {W : Type v} {G : SimpleGraph V}
    {H : SimpleGraph W} {u : V} {x : {x : V // x ≠ u}} {a : W} :
    (blowup G H u).Adj (.inl x) (.inr a) ↔ G.Adj x.1 u := Iff.rfl

@[simp] theorem blowup_adj_inr_inl {V : Type u} {W : Type v} {G : SimpleGraph V}
    {H : SimpleGraph W} {u : V} {a : W} {y : {x : V // x ≠ u}} :
    (blowup G H u).Adj (.inr a) (.inl y) ↔ G.Adj u y.1 := Iff.rfl

/-- **Proposition 1** (`prop:blowup`): If `G` and `H` are trivially perfect graphs and `N_G[u]` is
a clique in `G`, then the blow-up `G(u → H)` is trivially perfect. -/
theorem prop_blowup {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : IsTriviallyPerfect G) (hH : IsTriviallyPerfect H) {u : V}
    (hcl : G.IsClique (closedNeighborSet G u)) :
    IsTriviallyPerfect (blowup G H u) := by
  rw [isTriviallyPerfect_iff_isP4C4Free]
  have hfG := isTriviallyPerfect_iff_isP4C4Free.mp hG
  have hfH := isTriviallyPerfect_iff_isP4C4Free.mp hH
  have hcl_nbr : ∀ x y : {x : V // x ≠ u}, G.Adj x.1 u → G.Adj y.1 u → x ≠ y → G.Adj x.1 y.1 :=
    fun x y hx hy hne ↦ hcl (Or.inr hx.symm) (Or.inr hy.symm) (Subtype.coe_ne_coe.mpr hne)
  constructor
  · intro a b c d ⟨hab, hbc, hcd, hac, had, hbd⟩
    cases a with
    | inl a => cases b with
      | inl b => cases c with
        | inl c => cases d with
          | inl d => exact hfG.1 a.1 b.1 c.1 d.1 ⟨hab, hbc, hcd, hac, had, hbd⟩
          | inr d => exact hfG.1 a.1 b.1 c.1 u ⟨hab, hbc, hcd, hac, had, hbd⟩
        | inr c => cases d with
          | inl d => exact hfG.1 a.1 b.1 u d.1 ⟨hab, hbc, hcd, hac, had, hbd⟩
          | inr d => exact hbd hbc
      | inr b => cases c with
        | inl c => cases d with
          | inl d => exact hfG.1 a.1 u c.1 d.1 ⟨hab, hbc, hcd, hac, had, hbd⟩
          | inr d =>
            have hne : a ≠ c := fun h ↦ by subst h; exact had hab
            exact hac (hcl_nbr a c hab hbc.symm hne)
        | inr c => cases d with
          | inl d => exact had (hcl_nbr a d hab hcd.symm (fun h ↦ by subst h; exact hac hab))
          | inr d => exact hac hab
    | inr a => cases b with
      | inl b => cases c with
        | inl c => cases d with
          | inl d => exact hfG.1 u b.1 c.1 d.1 ⟨hab, hbc, hcd, hac, had, hbd⟩
          | inr d => exact hac hcd.symm
        | inr c => cases d with
          | inl d =>
            have hne : b ≠ d := fun h ↦ by subst h; exact had hab
            exact hbd (hcl_nbr b d hab.symm hcd.symm hne)
          | inr d => exact hbd hab.symm
      | inr b => cases c with
        | inl c => cases d with
          | inl d => exact hac hbc
          | inr d => exact hac hbc
        | inr c => cases d with
          | inl d => exact had hcd
          | inr d => exact hfH.1 a b c d ⟨hab, hbc, hcd, hac, had, hbd⟩
  · intro a b c d ⟨hab, hbc, hcd, hda, hac, hbd, hne_ac, hne_bd⟩
    cases a with
    | inl a => cases b with
      | inl b => cases c with
        | inl c => cases d with
          | inl d =>
            exact hfG.2 a.1 b.1 c.1 d.1 ⟨hab, hbc, hcd, hda, hac, hbd,
              fun h ↦ hne_ac (congrArg Sum.inl (Subtype.ext h)),
              fun h ↦ hne_bd (congrArg Sum.inl (Subtype.ext h))⟩
          | inr d =>
            exact hfG.2 a.1 b.1 c.1 u ⟨hab, hbc, hcd, hda, hac, hbd,
              fun h ↦ hne_ac (congrArg Sum.inl (Subtype.ext h)), b.2⟩
        | inr c => cases d with
          | inl d =>
            exact hfG.2 a.1 b.1 u d.1 ⟨hab, hbc, hcd, hda, hac, hbd,
              a.2, fun h ↦ hne_bd (congrArg Sum.inl (Subtype.ext h))⟩
          | inr d => exact hbd hbc
      | inr b => cases c with
        | inl c => cases d with
          | inl d =>
            exact hfG.2 a.1 u c.1 d.1 ⟨hab, hbc, hcd, hda, hac, hbd,
              fun h ↦ hne_ac (congrArg Sum.inl (Subtype.ext h)), d.2.symm⟩
          | inr d =>
            exact hac (hcl_nbr a c hab hbc.symm (fun h ↦ hne_ac (congrArg Sum.inl h)))
        | inr c => cases d with
          | inl d => exact hac hab
          | inr d => exact hac hab
    | inr a => cases b with
      | inl b => cases c with
        | inl c => cases d with
          | inl d =>
            exact hfG.2 u b.1 c.1 d.1 ⟨hab, hbc, hcd, hda, hac, hbd,
              c.2.symm, fun h ↦ hne_bd (congrArg Sum.inl (Subtype.ext h))⟩
          | inr d => exact hac hcd.symm
        | inr c => cases d with
          | inl d =>
            exact hbd (hcl_nbr b d hab.symm hcd.symm (fun h ↦ hne_bd (congrArg Sum.inl h)))
          | inr d => exact hbd hab.symm
      | inr b => cases c with
        | inl c => cases d with
          | inl d => exact hac hbc
          | inr d => exact hac hbc
        | inr c => cases d with
          | inl d => exact hbd hda.symm
          | inr d =>
            exact hfH.2 a b c d ⟨hab, hbc, hcd, hda, hac, hbd,
              fun h ↦ hne_ac (congrArg Sum.inr h), fun h ↦ hne_bd (congrArg Sum.inr h)⟩

/-- Blowing up a vertex `u` by a clique `⊤` (true-twin addition) ALWAYS preserves trivial
perfection, with no clique hypothesis on `N_G[u]`. -/
theorem isTriviallyPerfect_blowup_top {V W : Type u} {G : SimpleGraph V}
    (hG : IsTriviallyPerfect G) (u : V) :
    IsTriviallyPerfect (blowup G (⊤ : SimpleGraph W) u) := by
  rw [isTriviallyPerfect_iff_isP4C4Free]
  have hfG := isTriviallyPerfect_iff_isP4C4Free.mp hG
  constructor
  · intro a b c d ⟨hab, hbc, hcd, hac, had, hbd⟩
    cases a with
    | inl a => cases b with
      | inl b => cases c with
        | inl c => cases d with
          | inl d => exact hfG.1 a.1 b.1 c.1 d.1 ⟨hab, hbc, hcd, hac, had, hbd⟩
          | inr d => exact hfG.1 a.1 b.1 c.1 u ⟨hab, hbc, hcd, hac, had, hbd⟩
        | inr c => cases d with
          | inl d => exact hfG.1 a.1 b.1 u d.1 ⟨hab, hbc, hcd, hac, had, hbd⟩
          | inr d => exact hbd hbc
      | inr b => cases c with
        | inl c => cases d with
          | inl d => exact hfG.1 a.1 u c.1 d.1 ⟨hab, hbc, hcd, hac, had, hbd⟩
          | inr d => exact hbd (fun h ↦ by subst h; exact had hab)
        | inr c => cases d with
          | inl d => exact hbd hcd
          | inr d => exact hac hab
    | inr a => cases b with
      | inl b => cases c with
        | inl c => cases d with
          | inl d => exact hfG.1 u b.1 c.1 d.1 ⟨hab, hbc, hcd, hac, had, hbd⟩
          | inr d => exact had (fun h ↦ by subst h; exact hbd hab.symm)
        | inr c => cases d with
          | inl d => exact hac (fun h ↦ by subst h; exact had hcd)
          | inr d => exact hbd hab.symm
      | inr b => cases c with
        | inl c => cases d with
          | inl d => exact hac hbc
          | inr d => exact hac hbc
        | inr c => cases d with
          | inl d => exact had hcd
          | inr d => exact hac (fun h ↦ by subst h; exact had hcd)
  · intro a b c d ⟨hab, hbc, hcd, hda, hac, hbd, hne_ac, hne_bd⟩
    cases a with
    | inl a => cases b with
      | inl b => cases c with
        | inl c => cases d with
          | inl d =>
            exact hfG.2 a.1 b.1 c.1 d.1 ⟨hab, hbc, hcd, hda, hac, hbd,
              fun h ↦ hne_ac (congrArg Sum.inl (Subtype.ext h)),
              fun h ↦ hne_bd (congrArg Sum.inl (Subtype.ext h))⟩
          | inr d =>
            exact hfG.2 a.1 b.1 c.1 u ⟨hab, hbc, hcd, hda, hac, hbd,
              fun h ↦ hne_ac (congrArg Sum.inl (Subtype.ext h)), b.2⟩
        | inr c => cases d with
          | inl d =>
            exact hfG.2 a.1 b.1 u d.1 ⟨hab, hbc, hcd, hda, hac, hbd,
              a.2, fun h ↦ hne_bd (congrArg Sum.inl (Subtype.ext h))⟩
          | inr d => exact hbd hbc
      | inr b => cases c with
        | inl c => cases d with
          | inl d =>
            exact hfG.2 a.1 u c.1 d.1 ⟨hab, hbc, hcd, hda, hac, hbd,
              fun h ↦ hne_ac (congrArg Sum.inl (Subtype.ext h)), d.2.symm⟩
          | inr d => exact hbd (fun h ↦ hne_bd (congrArg Sum.inr h))
        | inr c => cases d with
          | inl d => exact hac hab
          | inr d => exact hac hab
    | inr a => cases b with
      | inl b => cases c with
        | inl c => cases d with
          | inl d =>
            exact hfG.2 u b.1 c.1 d.1 ⟨hab, hbc, hcd, hda, hac, hbd,
              c.2.symm, fun h ↦ hne_bd (congrArg Sum.inl (Subtype.ext h))⟩
          | inr d => exact hac hcd.symm
        | inr c => cases d with
          | inl d => exact hac (fun h ↦ hne_ac (congrArg Sum.inr h))
          | inr d => exact hbd hab.symm
      | inr b => cases c with
        | inl c => cases d with
          | inl d => exact hac hbc
          | inr d => exact hac hbc
        | inr c => cases d with
          | inl d => exact hbd hda.symm
          | inr d => exact hac (fun h ↦ hne_ac (congrArg Sum.inr h))

/-- Replacing a subset `M` in `H'` by a trivially perfect graph `G[M]` via a single representative
`u ∈ M` whose external neighborhood in `H'` is a clique preserves trivial perfection. -/
theorem isTriviallyPerfect_replace_module {V : Type u} {H' : SimpleGraph V}
    (hH' : IsTriviallyPerfect H') {M : Set V} {u : V} (huM : u ∈ M)
    (hcl : H'.IsClique {w | w ∉ M ∧ H'.Adj u w})
    {GM : SimpleGraph M} (hGM : IsTriviallyPerfect GM)
    (H : SimpleGraph V)
    (h_out : ∀ x y, x ∉ M → y ∉ M → (H.Adj x y ↔ H'.Adj x y))
    (h_in : ∀ (x y : M), H.Adj x.1 y.1 ↔ GM.Adj x y)
    (h_cross : ∀ x ∈ M, ∀ y, y ∉ M → (H.Adj x y ↔ H'.Adj u y)) :
    IsTriviallyPerfect H := by
  classical
  let Hu : SimpleGraph {v : V // v ∉ M ∨ v = u} := H'.induce {v | v ∉ M ∨ v = u}
  have hHu : IsTriviallyPerfect Hu := hH'.induce_set _
  let u₀ : {v : V // v ∉ M ∨ v = u} := ⟨u, Or.inr rfl⟩
  have hcl_u : Hu.IsClique (closedNeighborSet Hu u₀) := by
    rintro ⟨x, hx⟩ hxu ⟨y, hy⟩ hyu hne
    rcases hxu with hxeq | hxu <;> rcases hyu with hyeq | hyu
    · exact (hne (hxeq.trans hyeq.symm)).elim
    · rw [hxeq]; exact hyu
    · rw [hyeq]; exact hxu.symm
    · have hxu' : H'.Adj u x := hxu
      have hyu' : H'.Adj u y := hyu
      have hxnot : x ∉ M := hx.resolve_right (fun h ↦ H'.loopless.irrefl u (h ▸ hxu'))
      have hynot : y ∉ M := hy.resolve_right (fun h ↦ H'.loopless.irrefl u (h ▸ hyu'))
      exact hcl ⟨hxnot, hxu'⟩ ⟨hynot, hyu'⟩ (fun h ↦ hne (Subtype.ext h))
  have hbp := prop_blowup hHu hGM hcl_u
  let toV : {x : {v : V // v ∉ M ∨ v = u} // x ≠ u₀} ⊕ M → V
    | .inl x => x.1.1
    | .inr m => m.1
  let ofV : V → {x : {v : V // v ∉ M ∨ v = u} // x ≠ u₀} ⊕ M := fun v ↦
    if hv : v ∈ M then .inr ⟨v, hv⟩
    else .inl ⟨⟨v, Or.inl hv⟩, fun h ↦ hv (by
      have hv_eq : v = u := congrArg Subtype.val h
      exact hv_eq ▸ huM)⟩
  have hleft : Function.LeftInverse ofV toV := by
    rintro (⟨⟨x, hx⟩, hne⟩ | ⟨m, hm⟩)
    · have hxnot : x ∉ M := hx.resolve_right (fun h ↦ hne (Subtype.ext h))
      simp [toV, ofV, hxnot]
    · simp [toV, ofV, hm]
  have hright : Function.RightInverse ofV toV := by
    intro v
    by_cases hv : v ∈ M <;> simp [toV, ofV, hv]
  let iso : blowup Hu GM u₀ ≃g H :=
    { toEquiv := ⟨toV, ofV, hleft, hright⟩
      map_rel_iff' := by
        rintro (⟨⟨x, hx⟩, hne⟩ | ⟨m, hm⟩) (⟨⟨y, hy⟩, hne'⟩ | ⟨n, hn⟩)
        · have hxnot : x ∉ M := hx.resolve_right (fun h ↦ hne (Subtype.ext h))
          have hynot : y ∉ M := hy.resolve_right (fun h ↦ hne' (Subtype.ext h))
          exact h_out x y hxnot hynot
        · have hxnot : x ∉ M := hx.resolve_right (fun h ↦ hne (Subtype.ext h))
          change H.Adj x n ↔ H'.Adj x u
          rw [adj_comm, h_cross n hn x hxnot, adj_comm]
        · have hynot : y ∉ M := hy.resolve_right (fun h ↦ hne' (Subtype.ext h))
          exact h_cross m hm y hynot
        · exact h_in ⟨m, hm⟩ ⟨n, hn⟩ }
  exact (Iso.isTriviallyPerfect_iff iso).mp hbp

/-- Replacing a subset `C` in `H'` by a clique of true twins of a single representative `u ∈ C`
preserves trivial perfection (with no clique hypothesis on `N(u)`). -/
theorem isTriviallyPerfect_clone_clique {V : Type u} {H' : SimpleGraph V}
    (hH' : IsTriviallyPerfect H') {C : Set V} {u : V} (huC : u ∈ C)
    (H : SimpleGraph V)
    (h_out : ∀ x y, x ∉ C → y ∉ C → (H.Adj x y ↔ H'.Adj x y))
    (h_in : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → H.Adj x y)
    (h_cross : ∀ x ∈ C, ∀ y, y ∉ C → (H.Adj x y ↔ H'.Adj u y)) :
    IsTriviallyPerfect H := by
  classical
  let Hu : SimpleGraph {v : V // v ∉ C ∨ v = u} := H'.induce {v | v ∉ C ∨ v = u}
  have hHu : IsTriviallyPerfect Hu := hH'.induce_set _
  let u₀ : {v : V // v ∉ C ∨ v = u} := ⟨u, Or.inr rfl⟩
  have hbp := isTriviallyPerfect_blowup_top (W := C) hHu u₀
  let toV : {x : {v : V // v ∉ C ∨ v = u} // x ≠ u₀} ⊕ C → V
    | .inl x => x.1.1
    | .inr m => m.1
  let ofV : V → {x : {v : V // v ∉ C ∨ v = u} // x ≠ u₀} ⊕ C := fun v ↦
    if hv : v ∈ C then .inr ⟨v, hv⟩
    else .inl ⟨⟨v, Or.inl hv⟩, fun h ↦ hv (by
      have hv_eq : v = u := congrArg Subtype.val h
      exact hv_eq ▸ huC)⟩
  have hleft : Function.LeftInverse ofV toV := by
    rintro (⟨⟨x, hx⟩, hne⟩ | ⟨m, hm⟩)
    · have hxnot : x ∉ C := hx.resolve_right (fun h ↦ hne (Subtype.ext h))
      simp [toV, ofV, hxnot]
    · simp [toV, ofV, hm]
  have hright : Function.RightInverse ofV toV := by
    intro v
    by_cases hv : v ∈ C <;> simp [toV, ofV, hv]
  let iso : blowup Hu (⊤ : SimpleGraph C) u₀ ≃g H :=
    { toEquiv := ⟨toV, ofV, hleft, hright⟩
      map_rel_iff' := by
        rintro (⟨⟨x, hx⟩, hne⟩ | ⟨m, hm⟩) (⟨⟨y, hy⟩, hne'⟩ | ⟨n, hn⟩)
        · have hxnot : x ∉ C := hx.resolve_right (fun h ↦ hne (Subtype.ext h))
          have hynot : y ∉ C := hy.resolve_right (fun h ↦ hne' (Subtype.ext h))
          exact h_out x y hxnot hynot
        · have hxnot : x ∉ C := hx.resolve_right (fun h ↦ hne (Subtype.ext h))
          change H.Adj x n ↔ H'.Adj x u
          rw [adj_comm, h_cross n hn x hxnot, adj_comm]
        · have hynot : y ∉ C := hy.resolve_right (fun h ↦ hne' (Subtype.ext h))
          exact h_cross m hm y hynot
        · change H.Adj m n ↔ (⟨m, hm⟩ : C) ≠ ⟨n, hn⟩
          exact ⟨fun h heq ↦ H.loopless.irrefl m (by
              have hmn : m = n := congrArg Subtype.val heq
              exact hmn ▸ h),
            fun hne ↦ h_in m hm n hn (Subtype.coe_ne_coe.mpr hne)⟩ }
  exact (Iso.isTriviallyPerfect_iff iso).mp hbp

end Papers.arxiv_2306_16899
