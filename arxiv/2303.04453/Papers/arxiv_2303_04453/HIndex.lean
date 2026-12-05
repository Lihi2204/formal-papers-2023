module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Bogdan Alecu, Vladimir E. Alekseev, Aistis Atminas, Vadim Lozin, Viktor Zamaraev, "Graph
   parameters, implicit representations and factorial properties", arXiv:2303.04453,
   https://arxiv.org/abs/2303.04453v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.HereditaryGraph.ChainStarPartition
public import Papers.arxiv_2303_04453.Defs

import PaperLib.Combinatorics.Ramsey.DiagonalBounds
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases

/-!
# Graph $h$-Index and the Three Minimal Hereditary Classes of Unbounded $h$-Index

This module formalizes Subsection 3.4 (*$h$-index* and Theorem 10) of
Bogdan Alecu, Vladimir E. Alekseev, Aistis Atminas, Vadim Lozin, and Viktor Zamaraev, *Graph
parameters, implicit representations and factorial properties* (`arXiv:2303.04453`).

All characterizations of minimal hereditary classes of unbounded $h$-index (`thm_h_index`,
`unbounded_hIndex_iff_contains_minimal`, `exists_hIndex_bound_for_clique_biclique_starForest`,
`avoidsMinimalDoubleStarClasses_of_bounded_hIndex`, and
`bounded_doubleStarPartition_of_bounded_hIndex`) are proved purely under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2303_04453.completeGraphClass`,
  `Papers.arxiv_2303_04453.completeBipartiteClass`,
  `Papers.arxiv_2303_04453.starForestGraphClass`: the hereditary classes of complete graphs,
  complete bipartite graphs, and star forests.
- `Papers.arxiv_2303_04453.HasBoundedHIndex`, `Papers.arxiv_2303_04453.HasUnboundedHIndex`,
  `Papers.arxiv_2303_04453.FiniteSubset`, `Papers.arxiv_2303_04453.FiniteEquiv`,
  `Papers.arxiv_2303_04453.IsMinimalUnboundedHIndexClass`: finite-graph containment and
  minimality predicates for hereditary classes of unbounded $h$-index.

## Main results

- `Papers.arxiv_2303_04453.avoidsMinimalDoubleStarClasses_of_bounded_hIndex`,
  `Papers.arxiv_2303_04453.bounded_doubleStarPartition_of_bounded_hIndex`: bounded $h$-index
  implies bounded double-star partition number.
- `Papers.arxiv_2303_04453.exists_oriented_star_or_biclique_of_bipartite_deg`,
  `Papers.arxiv_2303_04453.obs_star_or_biclique_of_bipartite_deg`,
  `Papers.arxiv_2303_04453.obs_clique_biclique_or_indep_of_partition`,
  `Papers.arxiv_2303_04453.exists_hIndex_bound_for_clique_biclique_starForest`: Ramsey-theoretic
  extraction of induced $K_n$, $K_{n,n}$, or $nK_{1,n}$ from large $h$-index.
- `Papers.arxiv_2303_04453.unbounded_hIndex_iff_contains_minimal`,
  `Papers.arxiv_2303_04453.thm_h_index`: Theorem 10 characterizing the three minimal hereditary
  classes of unbounded $h$-index.
-/

public section

namespace Papers.arxiv_2303_04453

open SimpleGraph

section HIndex

private lemma neighborSet_subset_right_of_bip {V : Type*} {G : SimpleGraph V} {B W : Set V}
    (hbip : G.IsBipartiteWith B W) {u : V} (hu : u ∈ B) : G.neighborSet u ⊆ W := fun _ hadj ↦
  (hbip.mem_of_adj hadj).elim And.right fun ⟨h, _⟩ ↦
    (Set.disjoint_left.mp hbip.disjoint hu h).elim

private lemma not_adj_of_mem_left {V : Type*} {G : SimpleGraph V} {B W : Set V}
    (hbip : G.IsBipartiteWith B W) {u v : V} (hu : u ∈ B) (hv : v ∈ B) : ¬ G.Adj u v := fun h ↦
  Set.disjoint_left.mp hbip.disjoint hv (neighborSet_subset_right_of_bip hbip hu h)

private lemma exists_fin_emb_of_le_ncard {α : Type*} [Finite α] {S : Set α} {t : ℕ}
    (ht : t ≤ S.ncard) : Nonempty (Fin t ↪ S) :=
  ⟨(Fin.castLEEmb ((Nat.card_coe_set_eq S).symm ▸ ht)).trans (Finite.equivFin S).symm.toEmbedding⟩

/-- The hereditary class of complete graphs (`G = ⊤`). -/
def completeGraphClass : GraphClass := fun ⦃_⦄ G ↦ ∀ x y, x ≠ y → G.Adj x y

theorem completeGraphClass_def :
    completeGraphClass = fun ⦃_⦄ G ↦ ∀ x y, x ≠ y → G.Adj x y := by rfl

@[grind =] theorem completeGraphClass_apply {V : Type} (G : SimpleGraph V) :
    completeGraphClass G ↔ ∀ x y, x ≠ y → G.Adj x y := by rfl

theorem completeGraphClass_iff_eq_top {V : Type} (G : SimpleGraph V) :
    completeGraphClass G ↔ G = ⊤ :=
  ⟨fun h ↦ SimpleGraph.ext <| funext₂ fun x y ↦ propext ⟨G.ne_of_adj, h x y⟩,
   fun h _ _ hne ↦ h ▸ hne⟩

theorem isHereditaryGraphClass_completeGraphClass :
    IsHereditaryGraphClass completeGraphClass := by
  rw [isHereditaryGraphClass_def, isGraphClass_def]
  exact ⟨fun _ _ _ _ e hG x y hne ↦ e.symm.map_rel_iff.mp (hG _ _ (e.symm.injective.ne hne)),
    fun _ _ _ hG x y hne ↦ hG x.1 y.1 (Subtype.val_injective.ne hne)⟩

private lemma exists_embedding_completeGraph_of_completeGraphClass {V : Type} [Finite V]
    {G : SimpleGraph V} (hG : completeGraphClass G) {n : ℕ} (hn : Nat.card V ≤ n) :
    Nonempty (G ↪g completeGraph (Fin n)) := by
  classical
  let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
  refine ⟨⟨(e.toEmbedding).trans (Fin.castLEEmb hn), fun {x y} ↦ ?_⟩⟩
  simp only [completeGraph, top_adj, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
  exact ⟨fun hne ↦ hG x y fun hxy ↦ hne (by subst hxy; rfl),
    fun hadj ↦ (Fin.castLE_injective hn).ne (e.injective.ne (G.ne_of_adj hadj))⟩

/-- The hereditary class of complete bipartite graphs. -/
def completeBipartiteClass : GraphClass :=
  fun ⦃_⦄ G ↦ ∃ A B : Set _, G.IsBipartiteWith A B ∧ A ∪ B = Set.univ ∧
    ∀ a ∈ A, ∀ b ∈ B, G.Adj a b

theorem completeBipartiteClass_def :
    completeBipartiteClass = fun ⦃_⦄ G ↦
      ∃ A B : Set _, G.IsBipartiteWith A B ∧ A ∪ B = Set.univ ∧
        ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := by rfl

@[grind =] theorem completeBipartiteClass_apply {V : Type} (G : SimpleGraph V) :
    completeBipartiteClass G ↔
      ∃ A B : Set V, G.IsBipartiteWith A B ∧ A ∪ B = Set.univ ∧
        ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := by rfl

private lemma completeBipartiteClass_of_embedding {V W : Type} {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G ↪g H) (hH : completeBipartiteClass H) :
    completeBipartiteClass G := by
  obtain ⟨A, B, hbip, huniv, hall⟩ := hH
  exact ⟨f ⁻¹' A, f ⁻¹' B,
    ⟨hbip.disjoint.preimage f, fun {_ _} hadj ↦ hbip.mem_of_adj (f.map_rel_iff.mpr hadj)⟩,
    by rw [← Set.preimage_union, huniv, Set.preimage_univ],
    fun a ha b hb ↦ f.map_rel_iff.mp (hall (f a) ha (f b) hb)⟩

theorem isHereditaryGraphClass_completeBipartiteClass :
    IsHereditaryGraphClass completeBipartiteClass := by
  rw [isHereditaryGraphClass_def, isGraphClass_def]
  exact ⟨fun _ _ _ _ e hG ↦ completeBipartiteClass_of_embedding e.symm.toEmbedding hG,
    fun _ _ s hG ↦ completeBipartiteClass_of_embedding (Embedding.induce s) hG⟩

private lemma completeBipartiteClass_completeBipartiteGraph (α β : Type) :
    completeBipartiteClass (completeBipartiteGraph α β) :=
  ⟨Set.range Sum.inl, Set.range Sum.inr, IsBipartiteWith.completeBipartiteGraph α β,
    Set.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ by cases x <;> simp⟩,
    by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; simp [completeBipartiteGraph]⟩

private lemma exists_embedding_completeBipartiteGraph_of_completeBipartiteClass {V : Type}
    [Finite V] {G : SimpleGraph V} (hG : completeBipartiteClass G) :
    Nonempty (G ↪g completeBipartiteGraph (Fin (Nat.card V)) (Fin (Nat.card V))) := by
  classical
  obtain ⟨A, B, hbip, huniv, hall⟩ := hG
  obtain ⟨e⟩ : Nonempty (V ≃ Fin (Nat.card V)) := ⟨Finite.equivFin V⟩
  let f : V → Fin (Nat.card V) ⊕ Fin (Nat.card V) := fun v ↦
    if v ∈ A then .inl (e v) else .inr (e v)
  have hfinj : Function.Injective f := fun u v huv ↦ by
    by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
    · simp only [f, hu, hv, ↓reduceIte, Sum.inl.injEq] at huv; exact e.injective huv
    · simp [f, hu, hv] at huv
    · simp [f, hu, hv] at huv
    · simp only [f, hu, hv, ↓reduceIte, Sum.inr.injEq] at huv; exact e.injective huv
  refine ⟨⟨⟨f, hfinj⟩, fun {u v} ↦ ?_⟩⟩
  have memB : ∀ {x : V}, x ∉ A → x ∈ B := fun {x} hxA ↦
    (huniv ▸ Set.mem_univ x : x ∈ A ∪ B).elim (fun h ↦ (hxA h).elim) id
  by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
  · simp [f, hu, hv, completeBipartiteGraph, not_adj_of_mem_left hbip hu hv]
  · simp [f, hu, hv, completeBipartiteGraph, hall u hu v (memB hv)]
  · simp [f, hu, hv, completeBipartiteGraph, (hall v hv u (memB hu)).symm]
  · simp [f, hu, hv, completeBipartiteGraph, not_adj_of_mem_left hbip.symm (memB hu) (memB hv)]

private def completeBipartiteGraphMono {k n : ℕ} (hkn : k ≤ n) :
    completeBipartiteGraph (Fin k) (Fin k) ↪g completeBipartiteGraph (Fin n) (Fin n) where
  toEmbedding := Function.Embedding.sumMap (Fin.castLEEmb hkn) (Fin.castLEEmb hkn)
  map_rel_iff' {x y} := by rcases x with a | b <;> rcases y with c | d <;> simp

/-- The hereditary class of star forests ($P_4$-free acyclic graphs). -/
def starForestGraphClass : GraphClass :=
  fun ⦃_⦄ G ↦ G.IsAcyclic ∧ G.IsInducedSubgraphFree (pathGraph 4)

theorem starForestGraphClass_def :
    starForestGraphClass = fun ⦃_⦄ G ↦ G.IsAcyclic ∧ G.IsInducedSubgraphFree (pathGraph 4) := by
  rfl

@[grind =] theorem starForestGraphClass_apply {V : Type} (G : SimpleGraph V) :
    starForestGraphClass G ↔ G.IsAcyclic ∧ G.IsInducedSubgraphFree (pathGraph 4) := by rfl

private lemma starForestGraphClass_of_embedding {V W : Type} {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G ↪g H) (hH : starForestGraphClass H) : starForestGraphClass G :=
  ⟨hH.1.comap f.toHom f.injective, hH.2.of_embedding f⟩

theorem isHereditaryGraphClass_starForestGraphClass :
    IsHereditaryGraphClass starForestGraphClass := by
  rw [isHereditaryGraphClass_def, isGraphClass_def]
  exact ⟨fun _ _ _ _ e hG ↦ starForestGraphClass_of_embedding e.symm.toEmbedding hG,
    fun _ _ s hG ↦ starForestGraphClass_of_embedding (Embedding.induce s) hG⟩

private lemma starForest_snd_eq_none_of_two_adj {m n : ℕ} {x u v : Fin m × Option (Fin n)}
    (hxu : (starForest m n).Adj x u) (hxv : (starForest m n).Adj x v) (huv : u ≠ v) :
    x.2 = none := by
  rcases x with ⟨i, _ | j⟩
  · rfl
  · rw [starForest_adj, optionStarGraph_adj] at hxu hxv
    rcases u with ⟨iu, _ | ju⟩ <;> rcases v with ⟨iv, _ | jv⟩ <;> simp_all

private lemma starForestGraphClass_starForest (m n : ℕ) :
    starForestGraphClass (starForest m n) := by
  refine ⟨fun v₀ c hc ↦ ?_, (isInducedSubgraphFree_iff _ _).mpr ⟨fun f ↦ ?_⟩⟩
  · have hlen := hc.three_le_length
    rcases c with _ | @⟨_, v₁, _, h01, p₁⟩; · simp at hlen
    rcases p₁ with _ | @⟨_, v₂, _, h12, p₂⟩; · simp at hlen
    rcases p₂ with _ | @⟨_, v₃, _, h23, p₃⟩; · simp at hlen
    have hnodup := hc.isTrail.edges_nodup
    have hc1 := starForest_snd_eq_none_of_two_adj h01.symm h12
      (fun h ↦ by subst h; simp [Sym2.eq_swap] at hnodup)
    have hc2 := starForest_snd_eq_none_of_two_adj h12.symm h23
      (fun h ↦ by subst h; simp [Sym2.eq_swap] at hnodup)
    rw [starForest_adj, optionStarGraph_adj, hc1, hc2] at h12; simp at h12
  · have h01 : (starForest m n).Adj (f 0) (f 1) := f.map_rel_iff.mpr (by decide)
    have h12 : (starForest m n).Adj (f 1) (f 2) := f.map_rel_iff.mpr (by decide)
    have h23 : (starForest m n).Adj (f 2) (f 3) := f.map_rel_iff.mpr (by decide)
    have hc1 := starForest_snd_eq_none_of_two_adj h01.symm h12 (f.injective.ne (by decide))
    have hc2 := starForest_snd_eq_none_of_two_adj h12.symm h23 (f.injective.ne (by decide))
    rw [starForest_adj, optionStarGraph_adj, hc1, hc2] at h12; simp at h12

private def starForestMono {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) :
    starForest m₁ n₁ ↪g starForest m₂ n₂ where
  toFun p := (Fin.castLE hm p.1, p.2.map (Fin.castLE hn))
  inj' p₁ p₂ h := by
    rcases p₁ with ⟨i₁, _ | j₁⟩ <;> rcases p₂ with ⟨i₂, _ | j₂⟩ <;>
      simp only [Prod.mk.injEq, Option.map_none, Option.map_some, Option.some.injEq,
        reduceCtorEq, and_false, and_true] at h
    · exact Prod.ext (Fin.castLE_injective hm h) rfl
    · exact Prod.ext (Fin.castLE_injective hm h.1) (congrArg some (Fin.castLE_injective hn h.2))
  map_rel_iff' {p₁ p₂} := by
    change (starForest m₂ n₂).Adj (Fin.castLE hm p₁.1, p₁.2.map (Fin.castLE hn))
      (Fin.castLE hm p₂.1, p₂.2.map (Fin.castLE hn)) ↔ (starForest m₁ n₁).Adj p₁ p₂
    rcases p₁ with ⟨i₁, _ | j₁⟩ <;> rcases p₂ with ⟨i₂, _ | j₂⟩ <;>
      simp [starForest_adj, optionStarGraph_adj, (Fin.castLE_injective hm).eq_iff]

private lemma not_adj_of_two_step_acyclic {V : Type*} {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : a ≠ c) :
    ¬ G.Adj a c := fun hadj ↦ by
  have hp1 : (Walk.cons hadj Walk.nil).IsPath :=
    Walk.IsPath.cons Walk.IsPath.nil (by simp [G.ne_of_adj hadj])
  have hp2 : (Walk.cons hab (Walk.cons hbc Walk.nil)).IsPath :=
    Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [G.ne_of_adj hbc]))
      (by simp [G.ne_of_adj hab, hac])
  have hlen := congrArg (fun p : G.Path a c ↦ p.1.length)
    ((isAcyclic_iff_subsingleton_path.mp hacyc a c).elim ⟨_, hp1⟩ ⟨_, hp2⟩)
  simp at hlen

private lemma not_walk_three_of_acyclic_p4_free {V : Type*} {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) (hfree : G.IsInducedSubgraphFree (pathGraph 4))
    {a b c d : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hac_ne : a ≠ c) (hbd_ne : b ≠ d) : False := by
  have hnot_ac := not_adj_of_two_step_acyclic hacyc hab hbc hac_ne
  have hnot_bd := not_adj_of_two_step_acyclic hacyc hbc hcd hbd_ne
  have had_ne : a ≠ d := fun h ↦ hnot_ac (h ▸ hcd.symm)
  have hnot_ad : ¬ G.Adj a d := fun had ↦ by
    have hp1 : (Walk.cons had Walk.nil).IsPath :=
      Walk.IsPath.cons Walk.IsPath.nil (by simp [had_ne])
    have hp3 : (Walk.cons hab (Walk.cons hbc (Walk.cons hcd Walk.nil))).IsPath :=
      Walk.IsPath.cons
        (Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [G.ne_of_adj hcd]))
          (by simp [G.ne_of_adj hbc, hbd_ne]))
        (by simp [G.ne_of_adj hab, hac_ne, had_ne])
    have hlen := congrArg (fun p : G.Path a d ↦ p.1.length)
      ((isAcyclic_iff_subsingleton_path.mp hacyc a d).elim ⟨_, hp1⟩ ⟨_, hp3⟩)
    simp at hlen
  have hab_ne := G.ne_of_adj hab; have hbc_ne := G.ne_of_adj hbc; have hcd_ne := G.ne_of_adj hcd
  let g : Fin 4 → V := ![a, b, c, d]
  have hginj : Function.Injective g := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [g, hab_ne, hab_ne.symm, hac_ne, hac_ne.symm, had_ne,
      had_ne.symm, hbc_ne, hbc_ne.symm, hbd_ne, hbd_ne.symm, hcd_ne, hcd_ne.symm] at hij ⊢
  refine ((isInducedSubgraphFree_iff _ _).mp hfree).false ⟨⟨g, hginj⟩, fun {i j} ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp [g, pathGraph_adj, hab, hab.symm, hbc, hbc.symm, hcd,
    hcd.symm, hnot_ac, show ¬ G.Adj c a from fun h ↦ hnot_ac h.symm,
    hnot_bd, show ¬ G.Adj d b from fun h ↦ hnot_bd h.symm,
    hnot_ad, show ¬ G.Adj d a from fun h ↦ hnot_ad h.symm]

/-- On finite vertex types, `starForestGraphClass G` holds if and only if `G` embeds as an
induced subgraph into `starForest m n` for some `m, n : ℕ` (equivalently `starForestClass G`). -/
theorem starForestGraphClass_iff_exists_embedding_starForest {V : Type} [Finite V]
    (G : SimpleGraph V) :
    starForestGraphClass G ↔ ∃ m n : ℕ, Nonempty (G ↪g starForest m n) := by
  refine ⟨fun ⟨hacyc, hfree⟩ ↦ ?_,
    fun ⟨m, n, ⟨f⟩⟩ ↦ starForestGraphClass_of_embedding f (starForestGraphClass_starForest m n)⟩
  classical
  have : Finite G.ConnectedComponent :=
    Finite.of_surjective G.connectedComponentMk fun c ↦ c.ind fun v ↦ ⟨v, rfl⟩
  have hex_max : ∀ C : G.ConnectedComponent,
      ∃ r ∈ C.supp, ∀ u ∈ C.supp, (G.neighborSet u).ncard ≤ (G.neighborSet r).ncard := fun C ↦ by
    obtain ⟨v₀, hv₀⟩ := C.nonempty_supp
    obtain ⟨r, hrF, hmax⟩ := Finset.exists_max_image (Set.toFinite C.supp).toFinset
      (fun u ↦ (G.neighborSet u).ncard) ⟨v₀, (Set.Finite.mem_toFinset _).mpr hv₀⟩
    exact ⟨r, (Set.Finite.mem_toFinset _).mp hrF,
      fun u hu ↦ hmax u ((Set.Finite.mem_toFinset _).mpr hu)⟩
  let center : G.ConnectedComponent → V := fun C ↦ (hex_max C).choose
  have hcenter_mem : ∀ C, center C ∈ C.supp := fun C ↦ (hex_max C).choose_spec.1
  have hcenter_max : ∀ C u, u ∈ C.supp →
      (G.neighborSet u).ncard ≤ (G.neighborSet (center C)).ncard :=
    fun C ↦ (hex_max C).choose_spec.2
  have hadj_center : ∀ C v, v ∈ C.supp → v ≠ center C → G.Adj (center C) v :=
      fun C v hv hne ↦ by
    obtain ⟨w⟩ := ConnectedComponent.exact ((hcenter_mem C).trans hv.symm)
    suffices ∀ q : G.Walk (center C) v, q.IsPath → G.Adj (center C) v from
      this w.toPath.1 w.toPath.2
    intro q hqp
    cases q with
    | nil => exact (hne rfl).elim
    | @cons _ u₁ _ h01 q₁ =>
      cases q₁ with
      | nil => exact h01
      | @cons _ u₂ _ h12 q₂ =>
        have hnodup := hqp.support_nodup
        simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnodup
        cases q₂ with
        | nil =>
          have hne_cv : center C ≠ v := fun heq ↦ hnodup.1 (Or.inr (by simp [heq]))
          have h2le : 2 ≤ (G.neighborSet (center C)).ncard :=
            ((Set.ncard_pair hne_cv).symm.trans_le (Set.ncard_le_ncard (fun z hz ↦ by
              rcases Set.mem_insert_iff.mp hz with rfl | hz'
              exacts [h01.symm, (Set.mem_singleton_iff.mp hz') ▸ h12]) (Set.toFinite _))).trans
              (hcenter_max C u₁
                ((ConnectedComponent.eq.mpr h01.symm.reachable).trans (hcenter_mem C)))
          have hne_diff : (G.neighborSet (center C) \ {u₁}).Nonempty := by
            by_contra hempty
            rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
            have := (Set.ncard_le_ncard hempty (Set.toFinite _)).trans_eq (Set.ncard_singleton u₁)
            omega
          obtain ⟨z, hzr, hzu₁⟩ := hne_diff
          exact (not_walk_three_of_acyclic_p4_free hacyc hfree
            (G.adj_comm _ _ |>.mp hzr) h01 h12 hzu₁ hne_cv).elim
        | @cons _ u₃ _ h23 q₃ =>
          have hne_c_u2 : center C ≠ u₂ := fun heq ↦ hnodup.1 (Or.inr (by simp [heq]))
          have hne_u1_u3 : u₁ ≠ u₃ := fun heq ↦ by
            subst heq
            exact hnodup.2.1
              (by rw [Walk.support_cons, List.mem_cons]; exact Or.inr q₃.start_mem_support)
          exact (not_walk_three_of_acyclic_p4_free hacyc hfree h01 h12 h23
            hne_c_u2 hne_u1_u3).elim
  obtain ⟨eC⟩ : Nonempty (G.ConnectedComponent ≃ Fin (Nat.card G.ConnectedComponent)) :=
    ⟨Finite.equivFin _⟩
  obtain ⟨eV⟩ : Nonempty (V ≃ Fin (Nat.card V)) := ⟨Finite.equivFin V⟩
  let g : V → Fin (Nat.card G.ConnectedComponent) × Option (Fin (Nat.card V)) := fun v ↦
    (eC (G.connectedComponentMk v),
      if v = center (G.connectedComponentMk v) then none else some (eV v))
  have hginj : Function.Injective g := fun u v huv ↦ by
    have hC := eC.injective (Prod.mk.inj huv).1
    have h2 : (if u = center (G.connectedComponentMk u) then none else some (eV u)) =
        (if v = center (G.connectedComponentMk v) then none else some (eV v)) :=
      (Prod.mk.inj huv).2
    rw [hC] at h2
    by_cases hu : u = center (G.connectedComponentMk v) <;>
      by_cases hv : v = center (G.connectedComponentMk v)
    · exact hu.trans hv.symm
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hu).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hv h).elim)] at h2
      exact absurd h2 (Option.some_ne_none _).symm
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hu h).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h hv).elim)] at h2
      exact absurd h2 (Option.some_ne_none _)
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hu h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hv h).elim)] at h2
      exact eV.injective (Option.some.inj h2)
  refine ⟨Nat.card G.ConnectedComponent, Nat.card V, ⟨⟨⟨g, hginj⟩, fun {u v} ↦ ?_⟩⟩⟩
  change (starForest _ _).Adj (g u) (g v) ↔ G.Adj u v
  rw [starForest_adj, optionStarGraph_adj]
  constructor
  · rintro ⟨hCeq, hopt⟩
    have hC := eC.injective hCeq
    change (if u = center (G.connectedComponentMk u) then none else some (eV u)) = none ∧
        (if v = center (G.connectedComponentMk v) then none else some (eV v)).isSome = true ∨
      (if u = center (G.connectedComponentMk u) then none else some (eV u)).isSome = true ∧
        (if v = center (G.connectedComponentMk v) then none else some (eV v)) = none at hopt
    rw [hC] at hopt
    by_cases hu : u = center (G.connectedComponentMk v) <;>
      by_cases hv : v = center (G.connectedComponentMk v)
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hu).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h hv).elim)] at hopt
      simp at hopt
    · exact hu ▸ hadj_center (G.connectedComponentMk v) v rfl hv
    · exact hv ▸ (hadj_center (G.connectedComponentMk v) u hC hu).symm
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hu h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hv h).elim)] at hopt
      simp at hopt
  · intro huv
    have hC : G.connectedComponentMk u = G.connectedComponentMk v :=
      ConnectedComponent.eq.mpr huv.reachable
    have hne := G.ne_of_adj huv
    refine ⟨congrArg eC hC, ?_⟩
    change (if u = center (G.connectedComponentMk u) then none else some (eV u)) = none ∧
        (if v = center (G.connectedComponentMk v) then none else some (eV v)).isSome = true ∨
      (if u = center (G.connectedComponentMk u) then none else some (eV u)).isSome = true ∧
        (if v = center (G.connectedComponentMk v) then none else some (eV v)) = none
    rw [hC]
    by_cases hu : u = center (G.connectedComponentMk v)
    · have hv : v ≠ center (G.connectedComponentMk v) := fun h ↦ hne (hu.trans h.symm)
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hu).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hv h).elim)]
      exact Or.inl ⟨rfl, rfl⟩
    · by_cases hv : v = center (G.connectedComponentMk v)
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hu h).elim),
            ite_eq_left_iff.mpr (fun h ↦ (h hv).elim)]
        exact Or.inr ⟨rfl, rfl⟩
      · exact (not_adj_of_two_step_acyclic hacyc (hadj_center _ u hC hu).symm
          (hadj_center _ v rfl hv) hne huv).elim

private lemma hIndex_completeGraph_ge (k : ℕ) : k ≤ (completeGraph (Fin (k + 1))).hIndex := by
  rw [le_hIndex_iff, hasHIndexAtLeast_iff]
  refine ⟨{i : Fin (k + 1) | i.1 < k}, Set.toFinite _, ?_, fun i _ ↦ ?_⟩
  · have heq : {i : Fin (k + 1) | i.1 < k} =
        Set.range (Fin.castSucc : Fin k → Fin (k + 1)) := by
      ext i; simp only [Set.mem_ofPred_eq, Set.mem_range]
      exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
    rw [heq, Set.ncard_range_of_injective (@Fin.castSucc_injective k), Nat.card_fin]
  · have hcompl : ((completeGraph (Fin (k + 1))).neighborSet i)ᶜ = {i} := by
      ext j; simp [completeGraph, eq_comm]
    have hadd := Set.ncard_add_ncard_compl ((completeGraph (Fin (k + 1))).neighborSet i)
    rw [hcompl, Set.ncard_singleton, Nat.card_fin] at hadd; omega

private lemma hIndex_completeBipartiteGraph_ge (k : ℕ) :
    k ≤ (completeBipartiteGraph (Fin k) (Fin k)).hIndex := by
  rw [le_hIndex_iff, hasHIndexAtLeast_iff]
  refine ⟨Set.range Sum.inl, Set.toFinite _, ?_, ?_⟩
  · rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin]
  · rintro _ ⟨i, rfl⟩
    have hsub : Set.range (Sum.inr : Fin k → Fin k ⊕ Fin k) ⊆
        (completeBipartiteGraph (Fin k) (Fin k)).neighborSet (.inl i) := by
      rintro _ ⟨j, rfl⟩; simp [completeBipartiteGraph]
    exact (by rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin] :
      k = (Set.range (Sum.inr : Fin k → Fin k ⊕ Fin k)).ncard).trans_le
      (Set.ncard_le_ncard hsub (Set.toFinite _))

private lemma hIndex_starForest_ge (k : ℕ) : k ≤ (starForest k k).hIndex := by
  rw [le_hIndex_iff, hasHIndexAtLeast_iff]
  let cEmb : Fin k ↪ Fin k × Option (Fin k) :=
    ⟨fun i ↦ (i, none), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  refine ⟨Set.range cEmb, Set.toFinite _, ?_, ?_⟩
  · rw [Set.ncard_range_of_injective cEmb.injective, Nat.card_fin]
  · rintro _ ⟨i, rfl⟩
    let lEmb : Fin k ↪ Fin k × Option (Fin k) :=
      ⟨fun j ↦ (i, some j), fun _ _ h ↦ Option.some.inj (Prod.mk.inj h).2⟩
    have hsub : Set.range lEmb ⊆ (starForest k k).neighborSet (cEmb i) := by
      rintro _ ⟨j, rfl⟩
      change (starForest k k).Adj (i, none) (i, some j)
      rw [starForest_adj, optionStarGraph_adj]; exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    exact (by rw [Set.ncard_range_of_injective lEmb.injective, Nat.card_fin] :
      k = (Set.range lEmb).ncard).trans_le (Set.ncard_le_ncard hsub (Set.toFinite _))

/-- `completeGraphClass` has unbounded $h$-index on finite graphs. -/
theorem unbounded_hIndex_completeGraphClass :
    ¬ ∃ k : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V),
      completeGraphClass G → G.hIndex ≤ k := by
  rintro ⟨k, hk⟩
  have hle := hk (completeGraph (Fin (k + 1 + 1))) (fun _ _ hne ↦ hne)
  have hge := hIndex_completeGraph_ge (k + 1)
  omega

/-- `completeBipartiteClass` has unbounded $h$-index on finite graphs. -/
theorem unbounded_hIndex_completeBipartiteClass :
    ¬ ∃ k : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V),
      completeBipartiteClass G → G.hIndex ≤ k := by
  rintro ⟨k, hk⟩
  have hle := hk (completeBipartiteGraph (Fin (k + 1)) (Fin (k + 1)))
    (completeBipartiteClass_completeBipartiteGraph _ _)
  have hge := hIndex_completeBipartiteGraph_ge (k + 1)
  omega

/-- `starForestGraphClass` has unbounded $h$-index on finite graphs. -/
theorem unbounded_hIndex_starForestGraphClass :
    ¬ ∃ k : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V),
      starForestGraphClass G → G.hIndex ≤ k := by
  rintro ⟨k, hk⟩
  have hle := hk (starForest (k + 1) (k + 1)) (starForestGraphClass_starForest _ _)
  have hge := hIndex_starForest_ge (k + 1)
  omega

/-- Every graph class of bounded $h$-index on finite graphs avoids all ten minimal double-star
classes (under standard Lean axioms). -/
theorem avoidsMinimalDoubleStarClasses_of_bounded_hIndex {X : GraphClass}
    (hbdd : ∃ k : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), X G → G.hIndex ≤ k) :
    AvoidsMinimalDoubleStarClasses X := by
  obtain ⟨k, hk⟩ := hbdd
  let m := k + 1 + 1
  have not_mem_of_clique : ∀ {W : Type} [Finite W] {H : SimpleGraph W},
      (completeGraph (Fin m) ↪g H) → ¬ X H := fun f hXH ↦ by
    have h1 : k + 1 ≤ (completeGraph (Fin m)).hIndex := hIndex_completeGraph_ge (k + 1)
    have h2 := (hIndex_le_of_embedding f).trans (hk _ hXH)
    omega
  rw [avoidsMinimalDoubleStarClasses_iff]
  refine ⟨fun h ↦ not_mem_of_clique (disjCliquesOneIsoTop m).symm.toEmbedding
      ((GraphClass.subset_def _ _).mp h _
        (disjCliquesClass_apply _ |>.mpr ⟨1, m, ⟨Embedding.refl⟩⟩)),
    fun h ↦ not_mem_of_clique ⟨⟨(·, 0), fun _ _ heq ↦ (Prod.mk.inj heq).1⟩, fun {a b} ↦ by
      change (disjCliques m 1)ᶜ.Adj (a, 0) (b, 0) ↔ a ≠ b; simp [compl_adj, disjCliques_adj]⟩
      ((GraphClass.subset_def _ _).mp h (disjCliques m 1)ᶜ
        (complDisjCliquesClass_apply _ |>.mpr ⟨m, 1, ⟨Embedding.refl⟩⟩)),
    fun h ↦ by
      have h1 := hIndex_starForest_ge (k + 1)
      have h2 := hk (starForest (k + 1) (k + 1)) ((GraphClass.subset_def _ _).mp h _
        (starForestClass_apply _ |>.mpr ⟨k + 1, k + 1, ⟨Embedding.refl⟩⟩))
      omega,
    fun h ↦ ?_,
    fun h ↦ not_mem_of_clique ⟨⟨(·, none), fun _ _ heq ↦ (Prod.mk.inj heq).1⟩, fun {a b} ↦ by
      change (starForest m 1)ᶜ.Adj (a, none) (b, none) ↔ a ≠ b; simp [compl_adj, starForest_adj]⟩
      ((GraphClass.subset_def _ _).mp h (starForest m 1)ᶜ
        (complStarForestClass_apply _ |>.mpr ⟨m, 1, ⟨Embedding.refl⟩⟩)),
    fun h ↦ not_mem_of_clique ⟨⟨(·, none), fun _ _ heq ↦ (Prod.mk.inj heq).1⟩, fun {a b} ↦ by
      change (starForestBipartiteComplCompl m 1).Adj (a, none) (b, none) ↔ a ≠ b
      simp [starForestBipartiteComplCompl_adj]⟩
      ((GraphClass.subset_def _ _).mp h (starForestBipartiteComplCompl m 1)
        (complBipartiteComplStarForestClass_apply _ |>.mpr ⟨m, 1, ⟨Embedding.refl⟩⟩)),
    fun h ↦ not_mem_of_clique ⟨⟨(·, none), fun _ _ heq ↦ (Prod.mk.inj heq).1⟩, fun {a b} ↦ by
      change (starForestCenterClique m 1).Adj (a, none) (b, none) ↔ a ≠ b
      simp [starForestCenterClique_adj]⟩
      ((GraphClass.subset_def _ _).mp h (starForestCenterClique m 1)
        (starForestCenterCliqueClass_apply _ |>.mpr ⟨m, 1, ⟨Embedding.refl⟩⟩)),
    fun h ↦ not_mem_of_clique ⟨⟨(·, some 0), fun _ _ heq ↦ (Prod.mk.inj heq).1⟩, fun {a b} ↦ by
      change (starForestCenterClique m 1)ᶜ.Adj (a, some 0) (b, some 0) ↔ a ≠ b
      simp [compl_adj, starForestCenterClique_adj, starForest_adj]⟩
      ((GraphClass.subset_def _ _).mp h (starForestCenterClique m 1)ᶜ
        (complStarForestCenterCliqueClass_apply _ |>.mpr ⟨m, 1, ⟨Embedding.refl⟩⟩)),
    fun h ↦ not_mem_of_clique
      ⟨⟨(0, some ·), fun _ _ heq ↦ Option.some.inj (Prod.mk.inj heq).2⟩, fun {a b} ↦ by
        change (starForestLeafClique 1 m).Adj (0, some a) (0, some b) ↔ a ≠ b
        simp [starForestLeafClique_adj]⟩
      ((GraphClass.subset_def _ _).mp h (starForestLeafClique 1 m)
        (starForestLeafCliqueClass_apply _ |>.mpr ⟨1, m, ⟨Embedding.refl⟩⟩)),
    fun h ↦ not_mem_of_clique ⟨⟨(·, none), fun _ _ heq ↦ (Prod.mk.inj heq).1⟩, fun {a b} ↦ by
      change (starForestLeafClique m 1)ᶜ.Adj (a, none) (b, none) ↔ a ≠ b
      simp [compl_adj, starForestLeafClique_adj, starForest_adj]⟩
      ((GraphClass.subset_def _ _).mp h (starForestLeafClique m 1)ᶜ
        (complStarForestLeafCliqueClass_apply _ |>.mpr ⟨m, 1, ⟨Embedding.refl⟩⟩))⟩
  let topF : Fin (k + 1) ⊕ Fin (k + 1) → Fin (2 * (k + 1)) × Option (Fin 1) :=
    Sum.elim (fun a ↦ (⟨a.1, by omega⟩, none)) (fun b ↦ (⟨(k + 1) + b.1, by omega⟩, some 0))
  have htopF : Function.Injective topF := fun x y hxy ↦ by
    rcases x with a₁ | b₁ <;> rcases y with a₂ | b₂ <;>
      simp [topF, Fin.ext_iff] at hxy ⊢ <;> omega
  let f : completeBipartiteGraph (Fin (k + 1)) (Fin (k + 1)) ↪g
      (starForestBipartiteComplCompl (2 * (k + 1)) 1)ᶜ :=
    ⟨⟨topF, htopF⟩, fun {x y} ↦ by
      rcases x with a₁ | b₁ <;> rcases y with a₂ | b₂ <;>
        simp only [topF, compl_starForestBipartiteComplCompl_adj, completeBipartiteGraph] <;>
        simp [Fin.ext_iff] <;> omega⟩
  have h1 := hIndex_completeBipartiteGraph_ge (k + 1)
  have h2 := (hIndex_le_of_embedding f).trans (hk _ ((GraphClass.subset_def _ _).mp h _
    (bipartiteComplStarForestClass_apply _ |>.mpr ⟨2 * (k + 1), 1, ⟨Embedding.refl⟩⟩)))
  omega

/-- Every graph class of bounded $h$-index has bounded double-star partition number. -/
theorem bounded_doubleStarPartition_of_bounded_hIndex {X : GraphClass}
    (hbdd : ∃ k : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), X G → G.hIndex ≤ k) :
    ∃ k p : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), X G →
      G.HasDoubleStarPartitionLE k p := by
  obtain ⟨k, hk⟩ := hbdd
  let Y : GraphClass := fun ⦃V⦄ G ↦ Finite V ∧ G.hIndex ≤ k
  obtain ⟨m, p, hmp⟩ := exists_doubleStarPartition_of_avoidsMinimalDoubleStarClasses
    ((isHereditaryGraphClass_def Y).mpr
      ⟨(isGraphClass_def Y).mpr fun _ _ _ _ e ⟨h, hg⟩ ↦
          let _ := h; ⟨Finite.of_equiv _ e.toEquiv, e.symm.hIndex_eq.symm ▸ hg⟩,
        fun _ _ s ⟨h, hg⟩ ↦ let _ := h; ⟨Subtype.finite, (hIndex_induce_le _ s).trans hg⟩⟩)
    (avoidsMinimalDoubleStarClasses_of_bounded_hIndex ⟨k, fun _ _ _ h ↦ h.2⟩)
  exact ⟨m, p, fun _ _ G hG ↦ hmp G ⟨‹_›, hk G hG⟩⟩

/-! ### Bipartite Ramsey, Observations `(*)`, `(**)`, `(***)`, and Theorem 10 -/

private lemma exists_bipartiteRamsey.{u, v} :
    ∀ i₁ i₂ j₁ j₂ : ℕ, ∃ R : ℕ,
      ∀ {A : Type u} {B : Type v} (H : BipartiteGraph A B) (A₀ : Set A) (B₀ : Set B),
        A₀.Finite → B₀.Finite → R ≤ A₀.ncard → R ≤ B₀.ncard →
        (∃ (A' : Fin i₁ ↪ A₀) (B' : Fin i₂ ↪ B₀), ∀ a b, H.Adj (A' a).1 (B' b).1) ∨
        (∃ (A' : Fin j₁ ↪ A₀) (B' : Fin j₂ ↪ B₀), ∀ a b, ¬ H.Adj (A' a).1 (B' b).1) := by
  have key : ∀ s i₁ i₂ j₁ j₂ : ℕ, i₁ + j₁ = s →
      ∃ R : ℕ, ∀ (A : Type u) (B : Type v) (H : BipartiteGraph A B) (A₀ : Set A) (B₀ : Set B),
        A₀.Finite → B₀.Finite → R ≤ A₀.ncard → R ≤ B₀.ncard →
        (∃ (A' : Fin i₁ ↪ A₀) (B' : Fin i₂ ↪ B₀), ∀ a b, H.Adj (A' a).1 (B' b).1) ∨
        (∃ (A' : Fin j₁ ↪ A₀) (B' : Fin j₂ ↪ B₀), ∀ a b, ¬ H.Adj (A' a).1 (B' b).1) := by
    intro s
    induction s with
    | zero =>
      rintro i₁ i₂ j₁ j₂ hs
      obtain rfl : i₁ = 0 := by omega
      exact ⟨i₂, fun _ _ H A₀ B₀ _ hB _ hBc ↦ let _ : Finite B₀ := hB.to_subtype
        Or.inl ⟨Function.Embedding.ofIsEmpty, (Fin.castLEEmb
          ((Nat.card_coe_set_eq B₀).symm ▸ hBc)).trans (Finite.equivFin B₀).symm.toEmbedding,
          fun a ↦ a.elim0⟩⟩
    | succ s ih =>
      intro i₁ i₂ j₁ j₂ hs
      by_cases hi : i₁ = 0
      · subst hi
        exact ⟨i₂, fun _ _ H A₀ B₀ _ hB _ hBc ↦ let _ : Finite B₀ := hB.to_subtype
          Or.inl ⟨Function.Embedding.ofIsEmpty, (Fin.castLEEmb
            ((Nat.card_coe_set_eq B₀).symm ▸ hBc)).trans (Finite.equivFin B₀).symm.toEmbedding,
            fun a ↦ a.elim0⟩⟩
      by_cases hj : j₁ = 0
      · subst hj
        exact ⟨j₂, fun _ _ H A₀ B₀ _ hB _ hBc ↦ let _ : Finite B₀ := hB.to_subtype
          Or.inr ⟨Function.Embedding.ofIsEmpty, (Fin.castLEEmb
            ((Nat.card_coe_set_eq B₀).symm ▸ hBc)).trans (Finite.equivFin B₀).symm.toEmbedding,
            fun a ↦ a.elim0⟩⟩
      obtain ⟨k₁, hk₁⟩ : ∃ k₁, i₁ = k₁ + 1 := ⟨i₁ - 1, by omega⟩
      obtain ⟨k₂, hk₂⟩ : ∃ k₂, j₁ = k₂ + 1 := ⟨j₁ - 1, by omega⟩
      subst hk₁ hk₂
      obtain ⟨R₁, hR₁⟩ := ih k₁ i₂ (k₂ + 1) j₂ (by omega)
      obtain ⟨R₂, hR₂⟩ := ih (k₁ + 1) i₂ k₂ j₂ (by omega)
      refine ⟨max R₁ R₂ + max R₁ R₂ + 1, fun A B H A₀ B₀ hA hB hAc hBc ↦ ?_⟩
      obtain ⟨a₀, ha₀⟩ := Set.nonempty_of_ncard_ne_zero (by omega : A₀.ncard ≠ 0)
      let A₁ : Set A := A₀ \ {a₀}
      have hA₁fin : A₁.Finite := hA.subset Set.sdiff_subset
      have hA₁card : A₁.ncard + 1 = A₀.ncard := Set.ncard_sdiff_singleton_add_one ha₀ hA
      let B₁ : Set B := {b ∈ B₀ | H.Adj a₀ b}
      let B₂ : Set B := {b ∈ B₀ | ¬ H.Adj a₀ b}
      have hB₁fin : B₁.Finite := hB.subset (fun _ hb ↦ hb.1)
      have hB₂fin : B₂.Finite := hB.subset (fun _ hb ↦ hb.1)
      have hsumB : B₁.ncard + B₂.ncard = B₀.ncard := by
        classical
        have hun : B₁ ∪ B₂ = B₀ := Set.ext fun b ↦
          ⟨fun h ↦ h.elim And.left And.left,
           fun hb ↦ if hadj : H.Adj a₀ b then Or.inl ⟨hb, hadj⟩ else Or.inr ⟨hb, hadj⟩⟩
        have hdisjB : Disjoint B₁ B₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
        rw [← Set.ncard_union_eq hdisjB hB₁fin hB₂fin, hun]
      by_cases hB1 : R₁ ≤ B₁.ncard
      · rcases hR₁ A B H A₁ B₁ hA₁fin hB₁fin (by omega) hB1 with
            ⟨A', B', hAdj⟩ | ⟨A', B', hnAdj⟩
        · let tailA : Fin k₁ → A₀ := fun r ↦ ⟨(A' r).1, (A' r).2.1⟩
          let fA : Fin (k₁ + 1) → A₀ := Fin.cons ⟨a₀, ha₀⟩ tailA
          have hfA : Function.Injective fA := Fin.cons_injective_of_injective
            (by rintro ⟨r, hr⟩
                have hv : (A' r).1 = a₀ := congrArg (Subtype.val : A₀ → A) hr
                exact (A' r).2.2 (Set.mem_singleton_iff.mpr hv))
            (fun _ _ h ↦ A'.injective (Subtype.ext (congrArg (Subtype.val : A₀ → A) h)))
          let embB : Fin i₂ ↪ B₀ :=
            ⟨(fun b ↦ ⟨(B' b).1, (B' b).2.1⟩ : Fin i₂ → B₀),
              fun _ _ h ↦ B'.injective (Subtype.ext (congrArg (Subtype.val : B₀ → B) h))⟩
          refine Or.inl ⟨⟨fA, hfA⟩, embB, fun a b ↦ ?_⟩
          refine Fin.cases ?_ (fun r ↦ hAdj r b) a
          exact (B' b).2.2
        · let embA : Fin (k₂ + 1) ↪ A₀ :=
            ⟨(fun a ↦ ⟨(A' a).1, (A' a).2.1⟩ : Fin (k₂ + 1) → A₀),
              fun _ _ h ↦ A'.injective (Subtype.ext (congrArg (Subtype.val : A₀ → A) h))⟩
          let embB : Fin j₂ ↪ B₀ :=
            ⟨(fun b ↦ ⟨(B' b).1, (B' b).2.1⟩ : Fin j₂ → B₀),
              fun _ _ h ↦ B'.injective (Subtype.ext (congrArg (Subtype.val : B₀ → B) h))⟩
          exact Or.inr ⟨embA, embB, hnAdj⟩
      · rcases hR₂ A B H A₁ B₂ hA₁fin hB₂fin (by omega) (by omega) with
            ⟨A', B', hAdj⟩ | ⟨A', B', hnAdj⟩
        · let embA : Fin (k₁ + 1) ↪ A₀ :=
            ⟨(fun a ↦ ⟨(A' a).1, (A' a).2.1⟩ : Fin (k₁ + 1) → A₀),
              fun _ _ h ↦ A'.injective (Subtype.ext (congrArg (Subtype.val : A₀ → A) h))⟩
          let embB : Fin i₂ ↪ B₀ :=
            ⟨(fun b ↦ ⟨(B' b).1, (B' b).2.1⟩ : Fin i₂ → B₀),
              fun _ _ h ↦ B'.injective (Subtype.ext (congrArg (Subtype.val : B₀ → B) h))⟩
          exact Or.inl ⟨embA, embB, hAdj⟩
        · let tailA : Fin k₂ → A₀ := fun r ↦ ⟨(A' r).1, (A' r).2.1⟩
          let fA : Fin (k₂ + 1) → A₀ := Fin.cons ⟨a₀, ha₀⟩ tailA
          have hfA : Function.Injective fA := Fin.cons_injective_of_injective
            (by rintro ⟨r, hr⟩
                have hv : (A' r).1 = a₀ := congrArg (Subtype.val : A₀ → A) hr
                exact (A' r).2.2 (Set.mem_singleton_iff.mpr hv))
            (fun _ _ h ↦ A'.injective (Subtype.ext (congrArg (Subtype.val : A₀ → A) h)))
          let embB : Fin j₂ ↪ B₀ :=
            ⟨(fun b ↦ ⟨(B' b).1, (B' b).2.1⟩ : Fin j₂ → B₀),
              fun _ _ h ↦ B'.injective (Subtype.ext (congrArg (Subtype.val : B₀ → B) h))⟩
          refine Or.inr ⟨⟨fA, hfA⟩, embB, fun a b ↦ ?_⟩
          refine Fin.cases ?_ (fun r ↦ hnAdj r b) a
          exact (B' b).2.2
  exact fun i₁ i₂ j₁ j₂ ↦ let ⟨R, hR⟩ := key (i₁ + j₁) i₁ i₂ j₁ j₂ rfl; ⟨R, hR _ _⟩

/-- Oriented Observation `(*)` of Theorem 10: for all `n, m ≥ 1`, there exists `z` such that
every finite bipartite graph `(A, B)` containing a set `S ⊆ A` of at least `z` vertices each
having at least `z` neighbors in `B` contains either `completeBipartiteGraph (Fin n) (Fin n)` or
an induced `starForest m n` with all `m` star centers belonging to `S`. -/
theorem exists_oriented_star_or_biclique_of_bipartite_deg.{u} (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∃ z : ℕ, ∀ {V : Type u} [Finite V] (G : SimpleGraph V) (A B : Set V),
      G.IsBipartiteWith A B →
      ∀ S : Set V, S ⊆ A → z ≤ S.ncard → (∀ v ∈ S, z ≤ (G.neighborSet v ∩ B).ncard) →
      (Nonempty (completeBipartiteGraph (Fin n) (Fin n) ↪g G)) ∨
        (∃ f : starForest m n ↪g G, ∀ i : Fin m, f (i, none) ∈ S) := by
  suffices key : ∀ m' : ℕ, 1 ≤ m' → ∃ z : ℕ,
      ∀ {V : Type u} [Finite V] (G : SimpleGraph V) (A B : Set V),
        G.IsBipartiteWith A B →
        ∀ S : Set V, S ⊆ A → z ≤ S.ncard → (∀ v ∈ S, z ≤ (G.neighborSet v ∩ B).ncard) →
        (Nonempty (completeBipartiteGraph (Fin n) (Fin n) ↪g G)) ∨
          (∃ (C : Fin m' ↪ S) (L : Fin m' → Fin n ↪ B),
            (∀ i a, G.Adj (C i).1 (L i a).1) ∧
            (∀ i j a, i ≠ j → ¬ G.Adj (C i).1 (L j a).1)) by
    obtain ⟨z, hz⟩ := key m hm
    refine ⟨z, fun {V} _ G A B hbip S hSA hScard hSdeg ↦ ?_⟩
    rcases hz G A B hbip S hSA hScard hSdeg with hbic | ⟨C, L, hadj, hnadj⟩
    · exact Or.inl hbic
    · let f : Fin m × Option (Fin n) → V := fun
        | (i, none) => (C i).1 | (i, some a) => (L i a).1
      have hfinj : Function.Injective f := by
        rintro ⟨i₁, _ | a₁⟩ ⟨i₂, _ | a₂⟩ h <;> dsimp [f] at h
        · exact congrArg (·, none) (C.injective (Subtype.ext h))
        · exact (Set.disjoint_left.mp hbip.disjoint (hSA (C i₁).2) (h ▸ (L i₂ a₂).2)).elim
        · exact (Set.disjoint_left.mp hbip.disjoint (hSA (C i₂).2) (h.symm ▸ (L i₁ a₁).2)).elim
        · by_cases hij : i₁ = i₂
          · subst hij; exact congrArg (i₁, some ·) ((L i₁).injective (Subtype.ext h))
          · exact (hnadj i₁ i₂ a₂ hij (h ▸ hadj i₁ a₁)).elim
      refine Or.inr ⟨⟨⟨f, hfinj⟩, fun {p₁ p₂} ↦ ?_⟩, fun i ↦ (C i).2⟩
      rcases p₁ with ⟨i₁, x₁⟩; rcases p₂ with ⟨i₂, x₂⟩
      change G.Adj (f (i₁, x₁)) (f (i₂, x₂)) ↔ (starForest m n).Adj (i₁, x₁) (i₂, x₂)
      rw [starForest_adj, optionStarGraph_adj]
      rcases x₁ with _ | a₁ <;> rcases x₂ with _ | a₂
      · simp [f, not_adj_of_mem_left hbip (hSA (C i₁).2) (hSA (C i₂).2)]
      · by_cases hij : i₁ = i₂
        · subst hij; simp [f, hadj i₁ a₂]
        · simp [f, hij, hnadj i₁ i₂ a₂ hij]
      · by_cases hij : i₁ = i₂
        · subst hij; simp [f, (hadj i₁ a₁).symm]
        · simp [f, hij, show ¬ G.Adj (L i₁ a₁).1 (C i₂).1 from
            fun h ↦ hnadj i₂ i₁ a₁ (Ne.symm hij) h.symm]
      · simp [f, not_adj_of_mem_left hbip.symm (L i₁ a₁).2 (L i₂ a₂).2]
  intro m' hm'
  induction m' with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨n, fun {V} _ G A B hbip S hSA hScard hSdeg ↦ Or.inr ?_⟩
      obtain ⟨s, hs⟩ := Set.nonempty_of_ncard_ne_zero (by omega : S.ncard ≠ 0)
      obtain ⟨embL⟩ := exists_fin_emb_of_le_ncard (S := G.neighborSet s ∩ B) (t := n) (hSdeg s hs)
      let embB₀ : Fin n ↪ B :=
        ⟨(fun j ↦ ⟨(embL j).1, (embL j).2.2⟩ : Fin n → B),
          fun _ _ h ↦ embL.injective (Subtype.ext (congrArg (Subtype.val : B → V) h))⟩
      refine ⟨⟨fun _ ↦ ⟨s, hs⟩, fun a b _ ↦ (Fin.eq_zero a).trans (Fin.eq_zero b).symm⟩,
        fun _ ↦ embB₀, fun _ a ↦ (embL a).2.1,
        fun i j _ hij ↦ (hij ((Fin.eq_zero i).trans (Fin.eq_zero j).symm)).elim⟩
    · obtain ⟨z_prev, hz_prev⟩ := ih (Nat.one_le_iff_ne_zero.mpr hk0)
      let t := max n z_prev
      obtain ⟨R, hR⟩ := exists_bipartiteRamsey n n (t + 1) (t + 1)
      refine ⟨max R (t + 1), fun {V} _ G A B hbip S hSA hScard hSdeg ↦ ?_⟩
      obtain ⟨s₀, hs₀⟩ := Set.nonempty_of_ncard_ne_zero (by omega : S.ncard ≠ 0)
      obtain ⟨s, hsF, hs_min⟩ := Finset.exists_min_image (Set.toFinite S).toFinset
        (fun u ↦ (G.neighborSet u ∩ B).ncard) ⟨s₀, (Set.Finite.mem_toFinset _).mpr hs₀⟩
      have hsS : s ∈ S := (Set.Finite.mem_toFinset _).mp hsF
      let Ns : Set V := G.neighborSet s ∩ B
      have hNs_le : ∀ u ∈ S, Ns.ncard ≤ (G.neighborSet u ∩ B).ncard := fun u hu ↦
        hs_min u ((Set.Finite.mem_toFinset _).mpr hu)
      let SA : Set A := {x | x.1 ∈ S}
      let NsB : Set B := {y | y.1 ∈ Ns}
      have hSA_card : SA.ncard = S.ncard := by
        have himg : Subtype.val '' SA = S :=
          Set.ext fun u ↦ ⟨fun ⟨_, hx, h⟩ ↦ h ▸ hx, fun hu ↦ ⟨⟨u, hSA hu⟩, hu, rfl⟩⟩
        rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
      have hNsB_card : NsB.ncard = (G.neighborSet s ∩ B).ncard := by
        have himg : Subtype.val '' NsB = Ns :=
          Set.ext fun u ↦ ⟨fun ⟨_, hy, h⟩ ↦ h ▸ hy, fun hu ↦ ⟨⟨u, hu.2⟩, hu, rfl⟩⟩
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
      have hNs_deg := hSdeg s hsS
      have hR_le : R ≤ max R (t + 1) := le_max_left _ _
      rcases hR (BipartiteGraph.betweenParts G A B) SA NsB (Set.toFinite SA) (Set.toFinite NsB)
          (by omega) (by omega) with ⟨A', B', hAdj⟩ | ⟨A', B', hnAdj⟩
      · let f : Fin n ⊕ Fin n → V := Sum.elim (fun a ↦ (A' a).1.1) (fun b ↦ (B' b).1.1)
        have hfinj : Function.Injective f := fun x y hxy ↦ by
          rcases x with a₁ | b₁ <;> rcases y with a₂ | b₂ <;>
            simp only [f, Sum.elim_inl, Sum.elim_inr] at hxy
          · exact congrArg Sum.inl (A'.injective (Subtype.ext (Subtype.ext hxy)))
          · exact (Set.disjoint_left.mp hbip.disjoint (A' a₁).1.2 (hxy ▸ (B' b₂).1.2)).elim
          · exact (Set.disjoint_left.mp hbip.disjoint (A' a₂).1.2 (hxy.symm ▸ (B' b₁).1.2)).elim
          · exact congrArg Sum.inr (B'.injective (Subtype.ext (Subtype.ext hxy)))
        refine Or.inl ⟨⟨⟨f, hfinj⟩, fun {x y} ↦ ?_⟩⟩
        rcases x with a₁ | b₁ <;> rcases y with a₂ | b₂
        · simp [f, completeBipartiteGraph, not_adj_of_mem_left hbip (A' a₁).1.2 (A' a₂).1.2]
        · simpa [f, completeBipartiteGraph] using
            (BipartiteGraph.betweenParts_adj _ _ _ _ _).mp (hAdj a₁ b₂)
        · simpa [f, completeBipartiteGraph] using
            ((BipartiteGraph.betweenParts_adj _ _ _ _ _).mp (hAdj a₂ b₁)).symm
        · simp [f, completeBipartiteGraph,
            not_adj_of_mem_left hbip.symm (B' b₁).1.2 (B' b₂).1.2]
      · let S' : Set V := Set.range (fun i : Fin (t + 1) ↦ (A' i).1.1)
        let T : Set V := Set.range (fun j : Fin (t + 1) ↦ (B' j).1.1)
        have hS'A : S' ⊆ A := by rintro _ ⟨i, rfl⟩; exact (A' i).1.2
        have hS'S : S' ⊆ S := by rintro _ ⟨i, rfl⟩; exact (A' i).2
        have hT_Ns : T ⊆ Ns := by rintro _ ⟨j, rfl⟩; exact (B' j).2
        have hS'_card : t + 1 ≤ S'.ncard := by
          rw [Set.ncard_range_of_injective
            (fun _ _ h ↦ A'.injective (Subtype.ext (Subtype.ext h))), Nat.card_fin]
        have hT_card : t + 1 ≤ T.ncard := by
          rw [Set.ncard_range_of_injective
            (fun _ _ h ↦ B'.injective (Subtype.ext (Subtype.ext h))), Nat.card_fin]
        have hno_edges : ∀ u ∈ S', ∀ v ∈ T, ¬ G.Adj u v := by
          rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
          exact (BipartiteGraph.betweenParts_adj _ _ _ _ _).not.mp (hnAdj i j)
        have hs_not_S' : s ∉ S' := fun hs_mem ↦
          hno_edges s hs_mem (B' 0).1.1 (Set.mem_range_self 0) (B' 0).2.1
        let B'' : Set V := B \ Ns
        have hS'_deg : ∀ u ∈ S', z_prev ≤ (G.neighborSet u ∩ B'').ncard := fun u hu ↦ by
          have h1 : (G.neighborSet u ∩ B).ncard =
              (G.neighborSet u ∩ Ns).ncard + (G.neighborSet u ∩ B'').ncard := by
            have hun : (G.neighborSet u ∩ Ns) ∪ (G.neighborSet u ∩ B'') =
                G.neighborSet u ∩ B := by
              ext w; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff, Ns, B'']; tauto
            rw [← hun, Set.ncard_union_eq
              ((disjoint_sdiff_self_right.mono_left Set.inter_subset_right).mono_right
                Set.inter_subset_right)
              (Set.toFinite _) (Set.toFinite _)]
          have h2 : (G.neighborSet u ∩ Ns).ncard + T.ncard ≤ Ns.ncard := by
            have hdisj_uT : Disjoint (G.neighborSet u ∩ Ns) T :=
              Set.disjoint_left.mpr fun v hv hvT ↦ hno_edges u hu v hvT hv.1
            rw [← Set.ncard_union_eq hdisj_uT (Set.toFinite _) (Set.toFinite _)]
            exact Set.ncard_le_ncard
              (Set.union_subset Set.inter_subset_right hT_Ns) (Set.toFinite _)
          have h3 := hNs_le u (hS'S hu)
          have h4 : z_prev ≤ t := le_max_right n z_prev
          omega
        let S₀ : Set (A ∪ B'' : Set V) := {x | x.1 ∈ S'}
        let A₀ : Set (A ∪ B'' : Set V) := {x | x.1 ∈ A}
        let B₀ : Set (A ∪ B'' : Set V) := {x | x.1 ∈ B''}
        have hbip0 : (G.induce (A ∪ B'' : Set V)).IsBipartiteWith A₀ B₀ :=
          ⟨Set.disjoint_left.mpr fun _ hxA hxB ↦ Set.disjoint_left.mp hbip.disjoint hxA hxB.1,
           fun {x y} hadj ↦ by
            rcases hbip.mem_of_adj hadj with ⟨hxA, hyB⟩ | ⟨hxB, hyA⟩
            · exact Or.inl ⟨hxA,
                y.2.elim (fun h ↦ (Set.disjoint_left.mp hbip.disjoint h hyB).elim) id⟩
            · exact Or.inr ⟨x.2.elim (fun h ↦ (Set.disjoint_left.mp hbip.disjoint h hxB).elim) id,
                hyA⟩⟩
        have hS₀_card : z_prev ≤ S₀.ncard := by
          have himg : Subtype.val '' S₀ = S' :=
            Set.ext fun u ↦ ⟨fun ⟨_, hx, h⟩ ↦ h ▸ hx, fun hu ↦ ⟨⟨u, Or.inl (hS'A hu)⟩, hu, rfl⟩⟩
          rw [← Set.ncard_image_of_injective S₀ Subtype.val_injective, himg]
          have h4 : z_prev ≤ t := le_max_right n z_prev; omega
        have hS₀_deg : ∀ x ∈ S₀, z_prev ≤ ((G.induce (A ∪ B'')).neighborSet x ∩ B₀).ncard :=
            fun x hx ↦ by
          have himg : Subtype.val '' ((G.induce (A ∪ B'')).neighborSet x ∩ B₀) =
              G.neighborSet x.1 ∩ B'' := by
            ext u; simp only [Set.mem_image, Set.mem_inter_iff, mem_neighborSet, B₀]
            exact ⟨fun ⟨y, ⟨h1, h2⟩, h3⟩ ↦ h3 ▸ ⟨h1, h2⟩,
              fun ⟨h1, h2⟩ ↦ ⟨⟨u, Or.inr h2⟩, ⟨h1, h2⟩, rfl⟩⟩
          rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
          exact hS'_deg x.1 hx
        rcases hz_prev (G.induce (A ∪ B'')) A₀ B₀ hbip0 S₀ (fun _ hx ↦ hS'A hx)
            hS₀_card hS₀_deg with hbic | ⟨C, L, hadj, hnadj⟩
        · exact Or.inl (hbic.map ((Embedding.induce (A ∪ B'')).comp ·))
        · have hn_le_T : n ≤ T.ncard := (le_max_left n z_prev).trans (by omega)
          obtain ⟨embT⟩ := exists_fin_emb_of_le_ncard hn_le_T
          let tailC : Fin k → S := fun j ↦ ⟨(C j).1.1, hS'S (C j).2⟩
          let C' : Fin (k + 1) → S := Fin.cons ⟨s, hsS⟩ tailC
          have hC'inj : Function.Injective C' := Fin.cons_injective_of_injective
            (by rintro ⟨j, hj⟩; have hval : (C j).1.1 = s := congrArg (Subtype.val : S → V) hj
                exact hs_not_S' (hval ▸ (C j).2))
            (fun _ _ h ↦
              C.injective (Subtype.ext (Subtype.ext (congrArg (Subtype.val : S → V) h))))
          let L₀ : Fin n ↪ B :=
            ⟨(fun a ↦ ⟨(embT a).1, (hT_Ns (embT a).2).2⟩ : Fin n → B),
              fun _ _ h ↦ embT.injective (Subtype.ext (congrArg (Subtype.val : B → V) h))⟩
          let Ltail : Fin k → Fin n ↪ B := fun j ↦
            ⟨(fun a ↦ ⟨(L j a).1.1, (L j a).2.1⟩ : Fin n → B),
              fun _ _ h ↦
                (L j).injective (Subtype.ext (Subtype.ext (congrArg (Subtype.val : B → V) h)))⟩
          let L' : Fin (k + 1) → Fin n ↪ B := Fin.cases L₀ Ltail
          refine Or.inr ⟨⟨C', hC'inj⟩, L', fun i a ↦ ?_, fun i j a hij had ↦ ?_⟩
          · refine Fin.cases (motive := fun i ↦ G.Adj (C' i).1 (L' i a).1) ?_ ?_ i
            · exact (hT_Ns (embT a).2).1
            · intro i'; exact hadj i' a
          · revert i j hij had
            refine Fin.cases ?_ ?_
            · refine Fin.cases (fun h _ ↦ (h rfl).elim) fun j' _ had ↦ ?_
              exact (L j' a).2.2 ⟨had, (L j' a).2.1⟩
            · intro i'
              refine Fin.cases (fun _ had ↦ ?_) (fun j' hij had ↦ ?_)
              · exact hno_edges (C i').1.1 (C i').2 (embT a).1 (embT a).2 had
              · exact hnadj i' j' a (fun heq ↦ hij (congrArg Fin.succ heq)) had

/-- Observation `(*)` of Theorem 10: for all `n, m ≥ 1`, there exists `z` such that every finite
bipartite graph `(A, B)` containing a set `S ⊆ A` of at least `z` vertices each having at least `z`
neighbors in `B` contains either `completeBipartiteGraph (Fin n) (Fin n)` or `starForest m n` as an
induced subgraph. -/
theorem obs_star_or_biclique_of_bipartite_deg (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∃ z : ℕ, ∀ {V : Type*} [Finite V] (G : SimpleGraph V) (A B : Set V),
      G.IsBipartiteWith A B →
      ∀ S : Set V, S ⊆ A → z ≤ S.ncard → (∀ v ∈ S, z ≤ (G.neighborSet v ∩ B).ncard) →
      (Nonempty (completeBipartiteGraph (Fin n) (Fin n) ↪g G)) ∨
        (Nonempty (starForest m n ↪g G)) := by
  obtain ⟨z, hz⟩ := exists_oriented_star_or_biclique_of_bipartite_deg n m hn hm
  exact ⟨z, fun {V} _ G A B hbip S hSA hSc hSd ↦
    (hz G A B hbip S hSA hSc hSd).imp id fun ⟨f, _⟩ ↦ ⟨f⟩⟩

/-- Observation `(**)` of Theorem 10: for every `n ≥ 1`, there exists `m` such that any graph
whose vertex set partitions into `m` pairwise disjoint independent sets of size `n` contains
`completeGraph (Fin n)`, `completeBipartiteGraph (Fin n) (Fin n)`, or an independent set of
size `n * n` formed as the union of `n` of those parts. -/
theorem obs_clique_biclique_or_indep_of_partition (n : ℕ) (hn : 1 ≤ n) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ {V : Type*} (G : SimpleGraph V) (V_i : Fin m → Set V),
      Pairwise (Function.onFun Disjoint V_i) →
      (∀ i, G.IsIndepSet (V_i i)) →
      (∀ i, ∃ _φ : Fin n ≃ V_i i, True) →
      (Nonempty (completeGraph (Fin n) ↪g G)) ∨
      (Nonempty (completeBipartiteGraph (Fin n) (Fin n) ↪g G)) ∨
      (∃ J : Fin n ↪ Fin m, G.IsIndepSet (⋃ r, V_i (J r))) := by
  let κ := Set (Fin n × Fin n)
  let m := multicolorCliqueRamsey (fun _ : κ ↦ 2 * n)
  have hm1 : 1 ≤ m := by
    by_contra! hm0
    have hm_zero : multicolorCliqueRamsey (fun _ : κ ↦ 2 * n) = 0 := by omega
    have h_ram :=
      (isEdgeRamsey_iff.mp (isEdgeRamsey_top_multicolorCliqueRamsey (fun _ : κ ↦ 2 * n))) default
    rw [hm_zero] at h_ram
    obtain ⟨c, hc⟩ := h_ram
    obtain ⟨f⟩ := hc
    exact Fin.elim0 (f ⟨0, by omega⟩)
  refine ⟨m, hm1, fun {V} G V_i hdisj hind hbij ↦ ?_⟩
  classical
  choose φ _ using hbij
  let E_pat : Fin m → Fin m → Set (Fin n × Fin n) := fun i j ↦
    if i ≤ j then {p | G.Adj (φ i p.1).1 (φ j p.2).1}
    else {p | G.Adj (φ i p.2).1 (φ j p.1).1}
  let c : (⊤ : SimpleGraph (Fin m)).EdgeLabeling κ :=
    EdgeLabeling.mk (fun i j _ ↦ if i < j then E_pat i j else E_pat j i) fun i j hij ↦ by
      by_cases hlt : i < j
      · simp [hlt, lt_asymm hlt]
      · have hgt : j < i := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hij)
        simp [hlt, hgt]
  obtain ⟨E₀, hcopy⟩ := (isEdgeRamsey_iff.mp
    (isEdgeRamsey_top_multicolorCliqueRamsey (fun _ : κ ↦ 2 * n))) c
  obtain ⟨f⟩ := hcopy
  let idxFn : Fin (2 * n) → Fin m := fun r ↦ f (Tuple.sort f r)
  have idx_inj : Function.Injective idxFn := f.injective.comp (Tuple.sort f).injective
  have idx_mono : ∀ {a b : Fin (2 * n)}, a < b → idxFn a < idxFn b := fun {a b} hab ↦
    lt_of_le_of_ne (Tuple.monotone_sort f hab.le) (idx_inj.ne hab.ne)
  have hE₀ : ∀ {a b : Fin (2 * n)}, a < b → ∀ s t : Fin n,
      G.Adj (φ (idxFn a) s).1 (φ (idxFn b) t).1 ↔ (s, t) ∈ E₀ := fun {a b} hab s t ↦ by
    have hlt : idxFn a < idxFn b := idx_mono hab
    have hadj_c : (c.labelGraph E₀).Adj (idxFn a) (idxFn b) :=
      f.toHom.map_adj ((Tuple.sort f).injective.ne hab.ne)
    rw [EdgeLabeling.labelGraph_adj] at hadj_c
    obtain ⟨hne, hget⟩ := hadj_c
    have hget' : c.get (idxFn a) (idxFn b) hne = E₀ := hget
    change (EdgeLabeling.mk _ _).get (idxFn a) (idxFn b) hne = E₀ at hget'
    rw [EdgeLabeling.get_mk, ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim)] at hget'
    simp only [E_pat, ite_eq_left_iff.mpr (fun h ↦ (h hlt.le).elim)] at hget'
    rw [← hget']; exact Iff.rfl
  let castN : Fin n → Fin (2 * n) := fun r ↦ Fin.castLE (by omega) r
  let natN : Fin n → Fin (2 * n) := fun r ↦ ⟨n + r.1, by omega⟩
  have hcastN_inj : Function.Injective castN := Fin.castLE_injective (by omega)
  have hnatN_inj : Function.Injective natN := fun _ _ h ↦ Fin.ext (by
    have := congrArg Fin.val h; dsimp [natN] at this; omega)
  by_cases hEmpty : E₀ = ∅
  · refine Or.inr (Or.inr ⟨⟨fun r ↦ idxFn (castN r), idx_inj.comp hcastN_inj⟩, ?_⟩)
    intro x hx y hy hxy hadj
    simp only [Set.mem_iUnion] at hx hy
    obtain ⟨r₁, hr₁⟩ := hx; obtain ⟨r₂, hr₂⟩ := hy
    have hne_r : r₁ ≠ r₂ := fun heq ↦ by subst heq; exact hind _ hr₁ hr₂ hxy hadj
    have hmemE₀ : ∀ a b : Fin (2 * n), a < b → ∀ u ∈ V_i (idxFn a), ∀ v ∈ V_i (idxFn b),
        ¬ G.Adj u v := fun a b hab u hu v hv had ↦ by
      have hu' : (φ (idxFn a) ((φ (idxFn a)).symm ⟨u, hu⟩)).1 = u :=
        congrArg Subtype.val ((φ (idxFn a)).apply_symm_apply _)
      have hv' : (φ (idxFn b) ((φ (idxFn b)).symm ⟨v, hv⟩)).1 = v :=
        congrArg Subtype.val ((φ (idxFn b)).apply_symm_apply _)
      have hmem := (hE₀ hab _ _).mp (hu' ▸ hv' ▸ had)
      rw [hEmpty] at hmem; exact hmem
    rcases lt_or_gt_of_ne hne_r with hlt | hgt
    · exact hmemE₀ _ _ hlt x hr₁ y hr₂ hadj
    · exact hmemE₀ _ _ hgt y hr₂ x hr₁ hadj.symm
  · by_cases hdiag : ∃ t : Fin n, (t, t) ∈ E₀
    · obtain ⟨t, ht⟩ := hdiag
      let g : Fin n → V := fun r ↦ (φ (idxFn (castN r)) t).1
      have hginj : Function.Injective g := fun r₁ r₂ heq ↦ by_contra fun hne ↦ by
        have hmem2 : g r₁ ∈ V_i (idxFn (castN r₂)) := heq ▸ (φ (idxFn (castN r₂)) t).2
        exact Set.disjoint_left.mp (hdisj (idx_inj.ne (hcastN_inj.ne hne)))
          (φ (idxFn (castN r₁)) t).2 hmem2
      refine Or.inl ⟨⟨⟨g, hginj⟩, fun {r₁ r₂} ↦
        ⟨fun hadj heq ↦ G.loopless.irrefl _ (heq ▸ hadj), fun hne ↦ ?_⟩⟩⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (hE₀ hlt t t).mpr ht
      · exact ((hE₀ hgt t t).mpr ht).symm
    · push Not at hdiag
      obtain ⟨⟨s, t⟩, hst⟩ := Set.nonempty_iff_ne_empty.mpr hEmpty
      let g : Fin n ⊕ Fin n → V := Sum.elim
        (fun r ↦ (φ (idxFn (castN r)) s).1) (fun r ↦ (φ (idxFn (natN r)) t).1)
      have hginj : Function.Injective g := fun x y hxy ↦ by
        rcases x with r₁ | r₁ <;> rcases y with r₂ | r₂ <;>
          dsimp [g] at hxy
        · congr 1; by_contra hne
          exact Set.disjoint_left.mp (hdisj (idx_inj.ne (hcastN_inj.ne hne)))
            (φ _ s).2 (hxy ▸ (φ _ s).2)
        · have hne_idx : idxFn (castN r₁) ≠ idxFn (natN r₂) :=
            idx_inj.ne (fun h ↦ by have := congrArg Fin.val h; dsimp [castN, natN] at this; omega)
          exact (Set.disjoint_left.mp (hdisj hne_idx) (φ _ s).2 (hxy ▸ (φ _ t).2)).elim
        · have hne_idx : idxFn (natN r₁) ≠ idxFn (castN r₂) :=
            idx_inj.ne (fun h ↦ by have := congrArg Fin.val h; dsimp [castN, natN] at this; omega)
          exact (Set.disjoint_left.mp (hdisj hne_idx) (φ _ t).2 (hxy ▸ (φ _ s).2)).elim
        · congr 1; by_contra hne
          exact Set.disjoint_left.mp (hdisj (idx_inj.ne (hnatN_inj.ne hne)))
            (φ _ t).2 (hxy ▸ (φ _ t).2)
      refine Or.inr (Or.inl ⟨⟨⟨g, hginj⟩, fun {x y} ↦ ?_⟩⟩)
      change G.Adj (g x) (g y) ↔ (completeBipartiteGraph (Fin n) (Fin n)).Adj x y
      rcases x with r₁ | r₁ <;> rcases y with r₂ | r₂ <;> dsimp [g]
      · simp only [completeBipartiteGraph, Sum.isLeft_inl, Sum.isRight_inl, Bool.false_eq_true,
          and_false, false_and, or_self, iff_false]
        intro hadj
        have hne_r : r₁ ≠ r₂ := fun heq ↦ G.loopless.irrefl _ (heq ▸ hadj)
        rcases lt_or_gt_of_ne hne_r with hlt | hgt
        · exact hdiag s ((hE₀ hlt s s).mp hadj)
        · exact hdiag s ((hE₀ hgt s s).mp hadj.symm)
      · have hlt : castN r₁ < natN r₂ := Fin.mk_lt_mk.mpr (by omega)
        simp only [completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isRight_inr, and_self,
          Sum.isRight_inl, Bool.false_eq_true, Sum.isLeft_inr, or_false, iff_true]
        exact (hE₀ hlt s t).mpr hst
      · have hlt : castN r₂ < natN r₁ := Fin.mk_lt_mk.mpr (by omega)
        simp only [completeBipartiteGraph_adj, Sum.isLeft_inr, Bool.false_eq_true,
          Sum.isRight_inl, and_self, Sum.isRight_inr, Sum.isLeft_inl, or_true, iff_true]
        exact ((hE₀ hlt s t).mpr hst).symm
      · simp only [completeBipartiteGraph, Sum.isLeft_inr, Sum.isRight_inr, Bool.false_eq_true,
          and_false, false_and, or_self, iff_false]
        intro hadj
        have hne_r : r₁ ≠ r₂ := fun heq ↦ G.loopless.irrefl _ (heq ▸ hadj)
        rcases lt_or_gt_of_ne hne_r with hlt | hgt
        · exact hdiag t ((hE₀ (Fin.mk_lt_mk.mpr (by omega)) t t).mp hadj)
        · exact hdiag t ((hE₀ (Fin.mk_lt_mk.mpr (by omega)) t t).mp hadj.symm)

private lemma exists_clique_or_indep_in_set {V : Type*} [Finite V] (G : SimpleGraph V)
    {s t : ℕ} (_hs : 1 ≤ s) (_ht : 1 ≤ t) (S : Set V) (hS : cliqueRamsey s t ≤ S.ncard) :
    (Nonempty (completeGraph (Fin s) ↪g G)) ∨
      (∃ I : Set V, I ⊆ S ∧ I.ncard = t ∧ G.IsIndepSet I) := by
  classical
  let N := cliqueRamsey s t
  let embS : Fin N ↪ S :=
    (Fin.castLEEmb ((Nat.card_coe_set_eq S).symm ▸ hS)).trans (Finite.equivFin S).symm.toEmbedding
  let C : (⊤ : SimpleGraph (Fin N)).EdgeLabeling (Fin 2) :=
    EdgeLabeling.mk (fun a b _ ↦ if G.Adj (embS a).1 (embS b).1 then 0 else 1)
      (fun _ _ _ ↦ by simp [G.adj_comm])
  rcases (isEdgeRamsey₂_iff.mp (isEdgeRamsey₂_top_cliqueRamsey s t)) C with hc | hc
  · obtain ⟨f⟩ := hc
    let g : Fin s → V := fun i ↦ (embS (f i)).1
    have hginj : Function.Injective g :=
      fun _ _ heq ↦ f.injective (embS.injective (Subtype.ext heq))
    refine Or.inl ⟨⟨⟨g, hginj⟩, fun {i j} ↦ ?_⟩⟩
    change G.Adj (g i) (g j) ↔ (completeGraph (Fin s)).Adj i j
    refine ⟨fun hadj hij ↦ G.loopless.irrefl _ (hij ▸ hadj), fun hij ↦ ?_⟩
    have hadj_C := f.toHom.map_adj hij
    rw [EdgeLabeling.labelGraph_adj] at hadj_C
    obtain ⟨_, hget⟩ := hadj_C
    change (EdgeLabeling.mk _ _).get (f i) (f j) _ = (0 : Fin 2) at hget
    rw [EdgeLabeling.get_mk] at hget
    by_contra hnot
    dsimp only [g] at hnot
    rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)] at hget
    exact absurd hget (by decide)
  · obtain ⟨f⟩ := hc
    let g : Fin t → V := fun i ↦ (embS (f i)).1
    have hginj : Function.Injective g :=
      fun _ _ heq ↦ f.injective (embS.injective (Subtype.ext heq))
    refine Or.inr ⟨Set.range g, fun _ ⟨i, hi⟩ ↦ hi ▸ (embS (f i)).2, ?_, ?_⟩
    · rw [Set.ncard_range_of_injective hginj, Nat.card_fin]
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne hadj
      have hij : i ≠ j := fun h ↦ hne (congrArg g h)
      have hadj_C := f.toHom.map_adj hij
      rw [EdgeLabeling.labelGraph_adj] at hadj_C
      obtain ⟨_, hget⟩ := hadj_C
      change (EdgeLabeling.mk _ _).get (f i) (f j) _ = (1 : Fin 2) at hget
      rw [EdgeLabeling.get_mk, ite_eq_left_iff.mpr (fun h ↦ (h hadj).elim)] at hget
      exact absurd hget (by decide)

private lemma completeGraph_le_cliqueRamsey_of_le (n : ℕ) (_hn : 1 ≤ n) :
    n ≤ cliqueRamsey n n := by
  by_contra! hlt
  let C : (⊤ : SimpleGraph (Fin (cliqueRamsey n n))).EdgeLabeling (Fin 2) :=
    EdgeLabeling.mk (fun _ _ _ ↦ 0) fun _ _ _ ↦ rfl
  rcases (isEdgeRamsey₂_iff.mp (isEdgeRamsey₂_top_cliqueRamsey n n)) C with hc | hc <;>
    obtain ⟨f⟩ := hc
  · have hle := Fintype.card_le_of_injective f f.injective
    simp only [Fintype.card_fin] at hle; omega
  · have hle := Fintype.card_le_of_injective f f.injective
    simp only [Fintype.card_fin] at hle; omega

/-- Synthesis `(***)` of Theorem 10: for every `n ≥ 1`, there exists `d` such that every finite
graph `G` of $h$-index at least `d` contains `completeGraph (Fin n)`,
`completeBipartiteGraph (Fin n) (Fin n)`, or `starForest n n` as an induced subgraph. -/
theorem exists_hIndex_bound_for_clique_biclique_starForest (n : ℕ) (hn : 1 ≤ n) :
    ∃ d : ℕ, ∀ {V : Type*} [Finite V] (G : SimpleGraph V), d ≤ G.hIndex →
      (Nonempty (completeGraph (Fin n) ↪g G)) ∨
      (Nonempty (completeBipartiteGraph (Fin n) (Fin n) ↪g G)) ∨
      (Nonempty (starForest n n ↪g G)) := by
  let N := cliqueRamsey n n
  have hn_N : n ≤ N := completeGraph_le_cliqueRamsey_of_le n hn
  have hN1 : 1 ≤ N := hn.trans hn_N
  obtain ⟨m, hm1, hm⟩ := obs_clique_biclique_or_indep_of_partition n hn
  obtain ⟨z, hz⟩ := exists_oriented_star_or_biclique_of_bipartite_deg N m hN1 hm1
  let z' := max z n
  let d := max (cliqueRamsey n z') (z + z')
  refine ⟨d, fun {V} _ G hd ↦ ?_⟩
  obtain ⟨S, _, hScard, hSdeg⟩ := (hasHIndexAtLeast_iff G d).mp ((le_hIndex_iff G d).mp hd)
  rcases exists_clique_or_indep_in_set G hn (hn.trans (le_max_right z n)) S
      (hScard.symm ▸ le_max_left _ _) with hcl | ⟨S', hS'S, hS'card, hS'ind⟩
  · exact Or.inl hcl
  · let T' : Set V := S'ᶜ
    let G' : SimpleGraph V :=
      { Adj := fun u v ↦ G.Adj u v ∧ ((u ∈ S' ∧ v ∈ T') ∨ (u ∈ T' ∧ v ∈ S'))
        symm := ⟨fun _ _ ⟨h, hst⟩ ↦
          ⟨h.symm, hst.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩⟩
        loopless := ⟨fun _ ⟨h, _⟩ ↦ G.loopless.irrefl _ h⟩ }
    have hbip' : G'.IsBipartiteWith S' T' :=
      ⟨disjoint_compl_right, fun {_ _} ⟨_, hst⟩ ↦ hst⟩
    have hdeg' : ∀ v ∈ S', z ≤ (G'.neighborSet v ∩ T').ncard := fun v hvS' ↦ by
      have hv_deg := hSdeg v (hS'S hvS')
      have hsub : G.neighborSet v \ S' ⊆ G'.neighborSet v ∩ T' := fun w ⟨hw1, hw2⟩ ↦
        ⟨⟨hw1, Or.inl ⟨hvS', hw2⟩⟩, hw2⟩
      have hle := Set.ncard_le_ncard_sdiff_add_ncard (G.neighborSet v) S' (Set.toFinite S')
      have hcard_le := Set.ncard_le_ncard hsub (Set.toFinite _)
      have hd_ge : z + z' ≤ d := le_max_right _ _
      omega
    rcases hz G' S' T' hbip' S' (fun _ h ↦ h) (hS'card.symm ▸ le_max_left z n) hdeg' with
        hbic | ⟨f, hAllCent⟩
    · obtain ⟨f⟩ := hbic
      have hadj_lr : ∀ i j : Fin N, G'.Adj (f (.inl i)) (f (.inr j)) := fun i j ↦
        f.map_rel_iff.mpr (by simp [completeBipartiteGraph])
      have hside : (∀ i : Fin N, f (.inl i) ∈ S') ∨ (∀ j : Fin N, f (.inr j) ∈ S') := by
        rcases (hadj_lr ⟨0, hN1⟩ ⟨0, hN1⟩).2 with ⟨hL0, hR0⟩ | ⟨hL0, hR0⟩
        · exact Or.inl fun i ↦ (hadj_lr i ⟨0, hN1⟩).2.elim And.left fun ⟨_, h0S⟩ ↦
            (Set.disjoint_left.mp hbip'.disjoint h0S hR0).elim
        · exact Or.inr fun j ↦ (hadj_lr ⟨0, hN1⟩ j).2.elim
            (fun ⟨h0S, _⟩ ↦ (Set.disjoint_left.mp hbip'.disjoint h0S hL0).elim) And.right
      have handle_oriented : ∀ (L : Fin N ↪ V) (R : Fin N ↪ V),
          (∀ i, L i ∈ S') → (∀ i j, G.Adj (L i) (R j)) →
          (Nonempty (completeGraph (Fin n) ↪g G)) ∨
            (Nonempty (completeBipartiteGraph (Fin n) (Fin n) ↪g G)) := fun L R hLS hLR ↦ by
        let B : Set V := Set.range R
        have hB_card : N ≤ B.ncard := by
          rw [Set.ncard_range_of_injective R.injective, Nat.card_fin]
        rcases exists_clique_or_indep_in_set G hn hn B hB_card with
            hcl | ⟨I, hIB, hIcard, hIind⟩
        · exact Or.inl hcl
        · obtain ⟨embI⟩ := exists_fin_emb_of_le_ncard (S := I) (t := n) (by omega)
          let g : Fin n ⊕ Fin n → V :=
            Sum.elim (fun i ↦ L (Fin.castLE hn_N i)) (fun j ↦ (embI j).1)
          have hginj : Function.Injective g := fun x y hxy ↦ by
            rcases x with i₁ | j₁ <;> rcases y with i₂ | j₂ <;> dsimp [g] at hxy
            · exact congrArg Sum.inl (Fin.castLE_injective hn_N (L.injective hxy))
            · rcases hIB (embI j₂).2 with ⟨b, hb⟩
              exact absurd (hxy ▸ hb ▸ hLR (Fin.castLE hn_N i₁) b) (G.loopless.irrefl _)
            · rcases hIB (embI j₁).2 with ⟨b, hb⟩
              exact absurd (hxy.symm ▸ hb ▸ hLR (Fin.castLE hn_N i₂) b) (G.loopless.irrefl _)
            · exact congrArg Sum.inr (embI.injective (Subtype.ext hxy))
          refine Or.inr ⟨⟨⟨g, hginj⟩, fun {x y} ↦ ?_⟩⟩
          change G.Adj (g x) (g y) ↔ (completeBipartiteGraph (Fin n) (Fin n)).Adj x y
          rcases x with i₁ | j₁ <;> rcases y with i₂ | j₂ <;> dsimp [g]
          · simp only [completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isRight_inl,
              Bool.false_eq_true, and_false, and_true, or_self, iff_false]
            exact fun had ↦ hS'ind (hLS _) (hLS _) (G.ne_of_adj had) had
          · rcases hIB (embI j₂).2 with ⟨b, hb⟩
            simp only [completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isRight_inr, and_self,
              Sum.isRight_inl, Bool.false_eq_true, Sum.isLeft_inr, or_false, iff_true]
            rw [← hb]; exact hLR (Fin.castLE hn_N i₁) b
          · rcases hIB (embI j₁).2 with ⟨b, hb⟩
            simp only [completeBipartiteGraph_adj, Sum.isLeft_inr, Bool.false_eq_true,
              Sum.isRight_inl, and_self, Sum.isRight_inr, Sum.isLeft_inl, or_true, iff_true]
            rw [← hb]; exact (hLR (Fin.castLE hn_N i₂) b).symm
          · simp only [completeBipartiteGraph_adj, Sum.isLeft_inr, Bool.false_eq_true,
              Sum.isRight_inr, and_true, and_false, or_self, iff_false]
            exact fun had ↦ hIind (embI j₁).2 (embI j₂).2 (G.ne_of_adj had) had
      rcases hside with hLS | hRS
      · rcases handle_oriented ⟨fun i ↦ f (.inl i), fun _ _ h ↦ Sum.inl.inj (f.injective h)⟩
            ⟨fun j ↦ f (.inr j), fun _ _ h ↦ Sum.inr.inj (f.injective h)⟩ hLS
            (fun i j ↦ (hadj_lr i j).1) with hcl | hbic'
        exacts [Or.inl hcl, Or.inr (Or.inl hbic')]
      · rcases handle_oriented ⟨fun j ↦ f (.inr j), fun _ _ h ↦ Sum.inr.inj (f.injective h)⟩
            ⟨fun i ↦ f (.inl i), fun _ _ h ↦ Sum.inl.inj (f.injective h)⟩ hRS
            (fun j i ↦ (hadj_lr i j).1.symm) with hcl | hbic'
        exacts [Or.inl hcl, Or.inr (Or.inl hbic')]
    · have hleaf_T' : ∀ i : Fin m, ∀ j : Fin N, f (i, some j) ∈ T' := fun i j ↦ by
        have hj : G'.Adj (f (i, none)) (f (i, some j)) :=
          f.map_rel_iff.mpr (by simp [starForest_adj, optionStarGraph_adj])
        exact hj.2.elim And.right fun ⟨hcT, _⟩ ↦
          (Set.disjoint_left.mp hbip'.disjoint (hAllCent i) hcT).elim
      have hstep : ∀ i : Fin m,
          (Nonempty (completeGraph (Fin n) ↪g G)) ∨
            ∃ I : Set V, I ⊆ Set.range (fun j : Fin N ↦ f (i, some j)) ∧ I.ncard = n ∧
              G.IsIndepSet I := fun i ↦ by
        have hcard : N ≤ (Set.range (fun j : Fin N ↦ f (i, some j))).ncard := by
          rw [Set.ncard_range_of_injective (fun _ _ h ↦
            Option.some.inj (Prod.mk.inj (f.injective h)).2), Nat.card_fin]
        exact exists_clique_or_indep_in_set G hn hn _ hcard
      classical
      by_cases hex_cl : ∃ i : Fin m, Nonempty (completeGraph (Fin n) ↪g G)
      · exact Or.inl hex_cl.choose_spec
      · have hI : ∀ i : Fin m, ∃ I : Set V,
            I ⊆ Set.range (fun j : Fin N ↦ f (i, some j)) ∧ I.ncard = n ∧ G.IsIndepSet I :=
          fun i ↦ (hstep i).resolve_left fun h ↦ hex_cl ⟨i, h⟩
        choose V_i hVsub hVcard hVind using hI
        have hVdisj : Pairwise (Function.onFun Disjoint V_i) := fun i₁ i₂ hne ↦
          Set.disjoint_left.mpr fun v hv1 hv2 ↦ by
            rcases hVsub i₁ hv1 with ⟨j₁, rfl⟩
            rcases hVsub i₂ hv2 with ⟨j₂, hj2⟩
            exact hne (congrArg Prod.fst (f.injective hj2)).symm
        have hVbij : ∀ i : Fin m, ∃ φ : Fin n ≃ V_i i, True := fun i ↦ by
          have : Finite (V_i i) := Set.Finite.to_subtype (Set.toFinite _)
          exact ⟨(finCongr (by rw [Nat.card_coe_set_eq, hVcard i])).trans
            (Finite.equivFin _).symm, trivial⟩
        rcases hm G V_i hVdisj hVind hVbij with hcl | hbic | ⟨J, hJind⟩
        · exact Or.inl hcl
        · exact Or.inr (Or.inl hbic)
        · have hφ : ∀ r : Fin n, ∃ e : Fin n ≃ V_i (J r), True := fun r ↦ hVbij (J r)
          choose ψ _ using hφ
          let g : Fin n × Option (Fin n) → V := fun
            | (r, none) => f (J r, none)
            | (r, some a) => (ψ r a).1
          have hginj : Function.Injective g := by
            rintro ⟨r₁, _ | a₁⟩ ⟨r₂, _ | a₂⟩ heq <;> dsimp [g] at heq
            · exact congrArg (·, none) (J.injective (congrArg Prod.fst (f.injective heq)))
            · rcases hVsub (J r₂) (ψ r₂ a₂).2 with ⟨j, hj⟩
              exact absurd (f.injective (heq.trans hj.symm)) (by simp)
            · rcases hVsub (J r₁) (ψ r₁ a₁).2 with ⟨j, hj⟩
              exact absurd (f.injective (heq.symm.trans hj.symm)) (by simp)
            · by_cases hr : r₁ = r₂
              · subst hr; exact congrArg (r₁, some ·) ((ψ r₁).injective (Subtype.ext heq))
              · exact (Set.disjoint_left.mp (hVdisj (J.injective.ne hr)) (ψ r₁ a₁).2
                  (heq ▸ (ψ r₂ a₂).2)).elim
          refine Or.inr (Or.inr ⟨⟨⟨g, hginj⟩, fun {p₁ p₂} ↦ ?_⟩⟩)
          rcases p₁ with ⟨r₁, x₁⟩; rcases p₂ with ⟨r₂, x₂⟩
          change G.Adj (g (r₁, x₁)) (g (r₂, x₂)) ↔ (starForest n n).Adj (r₁, x₁) (r₂, x₂)
          rw [starForest_adj, optionStarGraph_adj]
          rcases x₁ with _ | a₁ <;> rcases x₂ with _ | a₂ <;> dsimp [g]
          · simp only [Bool.false_eq_true, and_false, and_true, or_self, iff_false]
            exact fun had ↦ hS'ind (hAllCent (J r₁)) (hAllCent (J r₂)) (G.ne_of_adj had) had
          · rcases hVsub (J r₂) (ψ r₂ a₂).2 with ⟨j, hj⟩
            have had_G' : G'.Adj (f (J r₁, none)) (f (J r₂, some j)) ↔ r₁ = r₂ := by
              rw [f.map_rel_iff, starForest_adj, optionStarGraph_adj]
              simp [J.injective.eq_iff]
            by_cases hr : r₁ = r₂
            · subst hr
              have hG' : G'.Adj (f (J r₁, none)) (ψ r₁ a₂).1 := hj ▸ had_G'.mpr rfl
              simp [hG'.1]
            · have hnotG' : ¬ G'.Adj (f (J r₁, none)) (ψ r₂ a₂).1 := by
                rw [← hj]; exact fun h ↦ hr (had_G'.mp h)
              have h1 : f (J r₁, none) ∈ S' := hAllCent (J r₁)
              have h2 : (ψ r₂ a₂).1 ∈ T' := hj ▸ hleaf_T' (J r₂) j
              simp only [hr, and_self, Bool.false_eq_true, reduceCtorEq, or_false, and_true,
                iff_false]
              exact fun had ↦ hnotG' ⟨had, Or.inl ⟨h1, h2⟩⟩
          · rcases hVsub (J r₁) (ψ r₁ a₁).2 with ⟨j, hj⟩
            have had_G' : G'.Adj (f (J r₂, none)) (f (J r₁, some j)) ↔ r₂ = r₁ := by
              rw [f.map_rel_iff, starForest_adj, optionStarGraph_adj]
              simp [J.injective.eq_iff]
            by_cases hr : r₁ = r₂
            · subst hr
              have hG' : G'.Adj (f (J r₁, none)) (ψ r₁ a₁).1 := hj ▸ had_G'.mpr rfl
              simp [hG'.1.symm]
            · have hnotG' : ¬ G'.Adj (f (J r₂, none)) (ψ r₁ a₁).1 := by
                rw [← hj]; exact fun h ↦ hr (had_G'.mp h).symm
              have h1 : f (J r₂, none) ∈ S' := hAllCent (J r₂)
              have h2 : (ψ r₁ a₁).1 ∈ T' := hj ▸ hleaf_T' (J r₁) j
              simp only [hr, reduceCtorEq, Bool.false_eq_true, and_self, or_true, and_true,
                iff_false]
              exact fun had ↦ hnotG' ⟨had.symm, Or.inl ⟨h1, h2⟩⟩
          · simp only [reduceCtorEq, and_true, and_false, or_self, iff_false]
            exact fun had ↦ hJind (Set.mem_iUnion.mpr ⟨r₁, (ψ r₁ a₁).2⟩)
              (Set.mem_iUnion.mpr ⟨r₂, (ψ r₂ a₂).2⟩) (G.ne_of_adj had) had

/-! ### Minimal Hereditary Classes of Unbounded $h$-Index (Theorem 10) -/

/-- A graph class `X` has **bounded $h$-index** on finite graphs if there exists `k : ℕ` bounding
`G.hIndex` across all finite graphs `G` belonging to `X`. -/
def HasBoundedHIndex (X : GraphClass) : Prop :=
  ∃ k : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), X G → G.hIndex ≤ k

theorem hasBoundedHIndex_def (X : GraphClass) :
    HasBoundedHIndex X =
      ∃ k : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), X G → G.hIndex ≤ k := by rfl

@[grind =] theorem hasBoundedHIndex_iff {X : GraphClass} :
    HasBoundedHIndex X ↔
      ∃ k : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), X G → G.hIndex ≤ k := by rfl

/-- A graph class `X` has **unbounded $h$-index** on finite graphs if `¬ HasBoundedHIndex X`. -/
def HasUnboundedHIndex (X : GraphClass) : Prop := ¬ HasBoundedHIndex X

theorem hasUnboundedHIndex_def (X : GraphClass) :
    HasUnboundedHIndex X = ¬ HasBoundedHIndex X := by rfl

@[grind =] theorem hasUnboundedHIndex_iff {X : GraphClass} :
    HasUnboundedHIndex X ↔ ¬ HasBoundedHIndex X := by rfl

/-- Inclusion `X ⊆ Y` of graph classes on finite graphs. -/
def FiniteSubset (X Y : GraphClass) : Prop :=
  ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), X G → Y G

theorem finiteSubset_def (X Y : GraphClass) :
    FiniteSubset X Y = ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), X G → Y G := by rfl

@[grind =] theorem finiteSubset_iff {X Y : GraphClass} :
    FiniteSubset X Y ↔ ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), X G → Y G := by rfl

/-- Equality of graph classes on finite graphs (`FiniteSubset X Y ∧ FiniteSubset Y X`). -/
def FiniteEquiv (X Y : GraphClass) : Prop := FiniteSubset X Y ∧ FiniteSubset Y X

theorem finiteEquiv_def (X Y : GraphClass) :
    FiniteEquiv X Y = (FiniteSubset X Y ∧ FiniteSubset Y X) := by rfl

@[grind =] theorem finiteEquiv_iff {X Y : GraphClass} :
    FiniteEquiv X Y ↔ FiniteSubset X Y ∧ FiniteSubset Y X := by rfl

theorem finiteEquiv_refl (X : GraphClass) : FiniteEquiv X X := ⟨fun _ _ _ h ↦ h, fun _ _ _ h ↦ h⟩

theorem finiteEquiv_symm {X Y : GraphClass} (h : FiniteEquiv X Y) : FiniteEquiv Y X :=
  ⟨h.2, h.1⟩

/-- Agreement on finite graphs between `starForestGraphClass` ($P_4$-free forests) and
`starForestClass` (induced subgraphs of `starForest m n`). -/
theorem finiteEquiv_starForestGraphClass_starForestClass :
    FiniteEquiv starForestGraphClass starForestClass :=
  ⟨fun _ _ G hG ↦ (starForestClass_apply G).mpr
      ((starForestGraphClass_iff_exists_embedding_starForest G).mp hG),
   fun _ _ G hG ↦ (starForestGraphClass_iff_exists_embedding_starForest G).mpr
      ((starForestClass_apply G).mp hG)⟩

/-- A hereditary graph class `X` is a **minimal hereditary class of unbounded $h$-index** if `X`
is hereditary, has unbounded $h$-index on finite graphs, and every hereditary subclass `Y` of `X`
(on finite graphs) of unbounded $h$-index contains `X` on finite graphs. -/
def IsMinimalUnboundedHIndexClass (X : GraphClass) : Prop :=
  IsHereditaryGraphClass X ∧ HasUnboundedHIndex X ∧
    ∀ Y : GraphClass, IsHereditaryGraphClass Y → HasUnboundedHIndex Y →
      FiniteSubset Y X → FiniteSubset X Y

theorem isMinimalUnboundedHIndexClass_def (X : GraphClass) :
    IsMinimalUnboundedHIndexClass X =
      (IsHereditaryGraphClass X ∧ HasUnboundedHIndex X ∧
        ∀ Y : GraphClass, IsHereditaryGraphClass Y → HasUnboundedHIndex Y →
          FiniteSubset Y X → FiniteSubset X Y) := by rfl

@[grind =] theorem isMinimalUnboundedHIndexClass_iff {X : GraphClass} :
    IsMinimalUnboundedHIndexClass X ↔
      IsHereditaryGraphClass X ∧ HasUnboundedHIndex X ∧
        ∀ Y : GraphClass, IsHereditaryGraphClass Y → HasUnboundedHIndex Y →
          FiniteSubset Y X → FiniteSubset X Y := by rfl

/-- A hereditary graph class `X` has unbounded $h$-index on finite graphs if and only if `X`
contains `starForestGraphClass`, `completeBipartiteClass`, or `completeGraphClass` on finite
graphs. -/
theorem unbounded_hIndex_iff_contains_minimal {X : GraphClass} (hX : IsHereditaryGraphClass X) :
    HasUnboundedHIndex X ↔
      FiniteSubset starForestGraphClass X ∨
        FiniteSubset completeBipartiteClass X ∨
        FiniteSubset completeGraphClass X := by
  refine ⟨fun hunb ↦ ?_, fun hsub ⟨k, hk⟩ ↦ ?_⟩
  · by_contra! hnot
    obtain ⟨hnot_sf, hnot_cb, hnot_cg⟩ := hnot
    rw [finiteSubset_iff] at hnot_sf hnot_cb hnot_cg
    push Not at hnot_sf hnot_cb hnot_cg
    obtain ⟨V₁, hfin₁, G₁, hG₁, hnX₁⟩ := hnot_sf
    obtain ⟨m₁, k₁, ⟨f₁⟩⟩ :=
      (@starForestGraphClass_iff_exists_embedding_starForest V₁ hfin₁ G₁).mp hG₁
    obtain ⟨V₂, hfin₂, G₂, hG₂, hnX₂⟩ := hnot_cb
    obtain ⟨f₂⟩ :=
      @exists_embedding_completeBipartiteGraph_of_completeBipartiteClass V₂ hfin₂ G₂ hG₂
    obtain ⟨V₃, hfin₃, G₃, hG₃, hnX₃⟩ := hnot_cg
    let n₁ := max m₁ k₁
    let n := max (max (max n₁ (@Nat.card V₂)) (@Nat.card V₃)) 1
    have hn1 : 1 ≤ n := le_max_right _ 1
    have hn_n1 : n₁ ≤ n :=
      ((le_max_left n₁ _).trans (le_max_left _ _)).trans (le_max_left _ 1)
    have hn_n2 : @Nat.card V₂ ≤ n :=
      ((le_max_right n₁ _).trans (le_max_left _ _)).trans (le_max_left _ 1)
    have hn_n3 : @Nat.card V₃ ≤ n := (le_max_right _ _).trans (le_max_left _ 1)
    have hnX_sf : ¬ X (starForest n n) := fun h ↦ hnX₁ <| hX.of_embedding
      ((starForestMono ((le_max_left m₁ k₁).trans hn_n1)
        ((le_max_right m₁ k₁).trans hn_n1)).comp f₁) h
    have hnX_cb : ¬ X (completeBipartiteGraph (Fin n) (Fin n)) := fun h ↦ hnX₂ <|
      hX.of_embedding ((completeBipartiteGraphMono hn_n2).comp f₂) h
    obtain ⟨f₃⟩ := @exists_embedding_completeGraph_of_completeGraphClass V₃ hfin₃ G₃ hG₃ n hn_n3
    have hnX_cg : ¬ X (completeGraph (Fin n)) := fun h ↦ hnX₃ (hX.of_embedding f₃ h)
    obtain ⟨d, hd⟩ := exists_hIndex_bound_for_clique_biclique_starForest n hn1
    refine hunb ⟨d, fun V _ G hXG ↦ ?_⟩
    by_contra! hgt
    rcases hd G hgt.le with hg | hg | hg
    · exact hg.elim fun g ↦ hnX_cg (hX.of_embedding g hXG)
    · exact hg.elim fun g ↦ hnX_cb (hX.of_embedding g hXG)
    · exact hg.elim fun g ↦ hnX_sf (hX.of_embedding g hXG)
  · rcases hsub with h | h | h
    · exact unbounded_hIndex_starForestGraphClass ⟨k, fun _ _ G hG ↦ hk G (h G hG)⟩
    · exact unbounded_hIndex_completeBipartiteClass ⟨k, fun _ _ G hG ↦ hk G (h G hG)⟩
    · exact unbounded_hIndex_completeGraphClass ⟨k, fun _ _ G hG ↦ hk G (h G hG)⟩

private lemma not_finiteSubset_completeGraph_starForest :
    ¬ FiniteSubset completeGraphClass starForestGraphClass := fun h ↦ by
  have hsf := h (completeGraph (Fin 3)) (fun _ _ hne ↦ hne)
  exact not_adj_of_two_step_acyclic hsf.1 (a := 0) (b := 1) (c := 2)
    (by decide) (by decide) (by decide) (by decide)

private lemma not_finiteSubset_completeBipartite_starForest :
    ¬ FiniteSubset completeBipartiteClass starForestGraphClass := fun h ↦ by
  have hsf := h (completeBipartiteGraph (Fin 2) (Fin 2))
    (completeBipartiteClass_completeBipartiteGraph _ _)
  exact not_walk_three_of_acyclic_p4_free hsf.1 hsf.2
    (a := .inl 0) (b := .inr 0) (c := .inl 1) (d := .inr 1)
    (by simp [completeBipartiteGraph]) (by simp [completeBipartiteGraph])
    (by simp [completeBipartiteGraph]) (by decide) (by decide)

private lemma not_finiteSubset_completeGraph_completeBipartite :
    ¬ FiniteSubset completeGraphClass completeBipartiteClass := fun h ↦ by
  obtain ⟨A, B, hbip, huniv, _⟩ := h (completeGraph (Fin 3)) (fun _ _ hne ↦ hne)
  have memAB : ∀ x : Fin 3, x ∈ A ∨ x ∈ B := fun x ↦
    (Set.mem_union x A B).mp (huniv ▸ Set.mem_univ x)
  rcases memAB 0 with h0A | h0B <;> rcases memAB 1 with h1A | h1B <;>
    rcases memAB 2 with h2A | h2B
  exacts [not_adj_of_mem_left hbip h0A h1A (by decide),
    not_adj_of_mem_left hbip h0A h1A (by decide),
    not_adj_of_mem_left hbip h0A h2A (by decide),
    not_adj_of_mem_left hbip.symm h1B h2B (by decide),
    not_adj_of_mem_left hbip h1A h2A (by decide),
    not_adj_of_mem_left hbip.symm h0B h2B (by decide),
    not_adj_of_mem_left hbip.symm h0B h1B (by decide),
    not_adj_of_mem_left hbip.symm h0B h1B (by decide)]

private lemma not_finiteSubset_starForest_completeBipartite :
    ¬ FiniteSubset starForestGraphClass completeBipartiteClass := fun h ↦ by
  obtain ⟨A, B, hbip, _, hall⟩ := h (starForest 2 1) (starForestGraphClass_starForest 2 1)
  have hadj0 : (starForest 2 1).Adj (0, none) (0, some 0) := by
    simp [starForest_adj, optionStarGraph_adj]
  have hadj1 : (starForest 2 1).Adj (1, none) (1, some 0) := by
    simp [starForest_adj, optionStarGraph_adj]
  have hn01 : ¬ (starForest 2 1).Adj (0, none) (1, none) := by simp [starForest_adj]
  have hn0s : ¬ (starForest 2 1).Adj (0, none) (1, some 0) := by simp [starForest_adj]
  rcases hbip.mem_of_adj hadj0 with ⟨h0A, _⟩ | ⟨h0B, _⟩ <;>
    rcases hbip.mem_of_adj hadj1 with ⟨h1A, h1sB⟩ | ⟨h1B, h1sA⟩
  exacts [hn0s (hall _ h0A _ h1sB), hn01 (hall _ h0A _ h1B),
    hn01 (hall _ h1A _ h0B).symm, hn0s (hall _ h1sA _ h0B).symm]

private lemma not_finiteSubset_completeBipartite_completeGraph :
    ¬ FiniteSubset completeBipartiteClass completeGraphClass := fun h ↦
  absurd (h (completeBipartiteGraph (Fin 2) (Fin 1))
    (completeBipartiteClass_completeBipartiteGraph _ _) (.inl 0) (.inl 1) (by decide))
    (by simp [completeBipartiteGraph])

private lemma not_finiteSubset_starForest_completeGraph :
    ¬ FiniteSubset starForestGraphClass completeGraphClass := fun h ↦
  absurd (h (starForest 2 0) (starForestGraphClass_starForest 2 0) (0, none) (1, none) (by decide))
    (by simp [starForest_adj])

/-- `starForestGraphClass` is a minimal hereditary class of unbounded $h$-index. -/
theorem isMinimalUnboundedHIndexClass_starForestGraphClass :
    IsMinimalUnboundedHIndexClass starForestGraphClass := by
  refine ⟨isHereditaryGraphClass_starForestGraphClass, unbounded_hIndex_starForestGraphClass,
    fun Y hY hunbY hYX ↦ ?_⟩
  rcases (unbounded_hIndex_iff_contains_minimal hY).mp hunbY with hsf | hcb | hcg
  · exact hsf
  · exact (not_finiteSubset_completeBipartite_starForest
      (fun _ _ G hG ↦ hYX G (hcb G hG))).elim
  · exact (not_finiteSubset_completeGraph_starForest
      (fun _ _ G hG ↦ hYX G (hcg G hG))).elim

/-- `completeBipartiteClass` is a minimal hereditary class of unbounded $h$-index. -/
theorem isMinimalUnboundedHIndexClass_completeBipartiteClass :
    IsMinimalUnboundedHIndexClass completeBipartiteClass := by
  refine ⟨isHereditaryGraphClass_completeBipartiteClass, unbounded_hIndex_completeBipartiteClass,
    fun Y hY hunbY hYX ↦ ?_⟩
  rcases (unbounded_hIndex_iff_contains_minimal hY).mp hunbY with hsf | hcb | hcg
  · exact (not_finiteSubset_starForest_completeBipartite
      (fun _ _ G hG ↦ hYX G (hsf G hG))).elim
  · exact hcb
  · exact (not_finiteSubset_completeGraph_completeBipartite
      (fun _ _ G hG ↦ hYX G (hcg G hG))).elim

/-- `completeGraphClass` is a minimal hereditary class of unbounded $h$-index. -/
theorem isMinimalUnboundedHIndexClass_completeGraphClass :
    IsMinimalUnboundedHIndexClass completeGraphClass := by
  refine ⟨isHereditaryGraphClass_completeGraphClass, unbounded_hIndex_completeGraphClass,
    fun Y hY hunbY hYX ↦ ?_⟩
  rcases (unbounded_hIndex_iff_contains_minimal hY).mp hunbY with hsf | hcb | hcg
  · exact (not_finiteSubset_starForest_completeGraph
      (fun _ _ G hG ↦ hYX G (hsf G hG))).elim
  · exact (not_finiteSubset_completeBipartite_completeGraph
      (fun _ _ G hG ↦ hYX G (hcb G hG))).elim
  · exact hcg

/-- **Theorem 10**: The classes of star forests (`starForestGraphClass`),
complete bipartite graphs (`completeBipartiteClass`), and complete graphs (`completeGraphClass`)
are the only three minimal hereditary classes of graphs of unbounded $h$-index. -/
theorem thm_h_index (X : GraphClass) (hX : IsHereditaryGraphClass X) :
    IsMinimalUnboundedHIndexClass X ↔
      FiniteEquiv X starForestGraphClass ∨
        FiniteEquiv X completeBipartiteClass ∨
        FiniteEquiv X completeGraphClass := by
  have trans_min {M : GraphClass} (hM : IsMinimalUnboundedHIndexClass M)
      (heq : FiniteEquiv X M) : IsMinimalUnboundedHIndexClass X := by
    refine ⟨hX, fun ⟨k, hk⟩ ↦ hM.2.1 ⟨k, fun _ _ G hG ↦ hk G (heq.2 G hG)⟩,
      fun Y hY hunbY hYX _ _ G hXG ↦ ?_⟩
    exact hM.2.2 Y hY hunbY (fun _ _ H hH ↦ heq.1 H (hYX H hH)) G (heq.1 G hXG)
  refine ⟨fun ⟨_, hunb, hmin⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases (unbounded_hIndex_iff_contains_minimal hX).mp hunb with hsf | hcb | hcg
    · exact Or.inl ⟨hmin _ isHereditaryGraphClass_starForestGraphClass
        unbounded_hIndex_starForestGraphClass hsf, hsf⟩
    · exact Or.inr (Or.inl ⟨hmin _ isHereditaryGraphClass_completeBipartiteClass
        unbounded_hIndex_completeBipartiteClass hcb, hcb⟩)
    · exact Or.inr (Or.inr ⟨hmin _ isHereditaryGraphClass_completeGraphClass
        unbounded_hIndex_completeGraphClass hcg, hcg⟩)
  · rcases h with hsf | hcb | hcg
    · exact trans_min isMinimalUnboundedHIndexClass_starForestGraphClass hsf
    · exact trans_min isMinimalUnboundedHIndexClass_completeBipartiteClass hcb
    · exact trans_min isMinimalUnboundedHIndexClass_completeGraphClass hcg

end HIndex

end Papers.arxiv_2303_04453
