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

public import PaperLib.Combinatorics.ExtremalGraphTheory.EdgeGeneralizedTuran
public import PaperLib.Combinatorics.SimpleGraph.GeneralizedMultipartite.DeltaSet
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Combinatorics.SimpleGraph.UniversalVerts
public import Papers.arxiv_2301_05678.Defs

import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueCovering.MoonMoser
import PaperLib.Combinatorics.ExtremalGraphTheory.ZykovSymmetrization

/-!
# Dominating Vertices, Subgraph Copies, and Star Weights

Definitions and foundational APIs for Kirsch and Nir's localized star-forbidding generalized
Turán framework (`arXiv:2301.05678v2`, §5.1), proved under standard Lean axioms.

## Source correspondence and errata

From `version2.tex`, §5.1 (lines 480–494, 505). In `thm:local_star`
(line 491), `starMaxDegree G T ≤ starContainmentSize G T` in general with equality when all
vertices of `H` are dominating; their strict separation on `H = S_2` is proved in `StarLocal`.
-/

public section

namespace SimpleGraph

/-- Compatibility alias for `PaperLib.SimpleGraph.commonNeighborsFinset`. -/
abbrev commonNeighborsFinset {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : Finset V :=
  PaperLib.SimpleGraph.commonNeighborsFinset G S

/-- Compatibility membership lemma for `SimpleGraph.commonNeighborsFinset`. -/
theorem mem_commonNeighborsFinset {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {u : V} :
    u ∈ G.commonNeighborsFinset S ↔ ∀ v ∈ S, G.Adj v u :=
  PaperLib.SimpleGraph.mem_commonNeighborsFinset G

end SimpleGraph

namespace Papers.arxiv_2301_05678
open Finset SimpleGraph
variable {V W : Type*}

/-! ### 1. Dominating Vertices (`universalFinset`) -/

/-- The finset $\mathrm{Dom}(G)$ of dominating vertices of a finite simple graph `G`. -/
noncomputable def universalFinset [Fintype V] (G : SimpleGraph V) : Finset V := by
  classical exact univ.filter G.IsUniversal
/-- Definitional characterization of `universalFinset` when `G.IsUniversal` is decidable. -/
theorem universalFinset_def [Fintype V] (G : SimpleGraph V) [DecidablePred G.IsUniversal] :
    universalFinset G = univ.filter G.IsUniversal := by ext v; simp [universalFinset]
/-- Membership in `universalFinset G` holds if and only if the vertex is universal in `G`. -/
@[simp, grind =]
theorem mem_universalFinset_iff [Fintype V] {G : SimpleGraph V} {v : V} :
    v ∈ universalFinset G ↔ G.IsUniversal v := by
  classical rw [universalFinset_def, mem_filter, and_iff_right (mem_univ v)]
/-- Coercing `universalFinset G` to `Set V` yields `G.universalVerts`. -/
@[simp, norm_cast]
theorem coe_universalFinset [Fintype V] (G : SimpleGraph V) :
    (universalFinset G : Set V) = G.universalVerts := by ext v; simp; rfl
/-- `#(universalFinset G)` equals `G.universalVerts.ncard`. -/
theorem card_universalFinset_eq_ncard_universalVerts [Fintype V] (G : SimpleGraph V) :
    #(universalFinset G) = G.universalVerts.ncard := by
  rw [← coe_universalFinset, Set.ncard_coe_finset]
/-- The dominating vertices `universalFinset G` form a clique in `G`. -/
theorem isClique_universalFinset [Fintype V] (G : SimpleGraph V) :
    G.IsClique (universalFinset G : Set V) := coe_universalFinset G ▸ G.isClique_universalVerts
/-- Graph isomorphisms preserve `#(universalFinset ·)`. -/
theorem card_universalFinset_congr [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) : #(universalFinset G) = #(universalFinset H) := by
  refine card_nbij φ (fun v hv ↦ ?_) (fun _ _ _ _ h ↦ φ.injective h) fun w hw ↦ ?_
  · rw [mem_coe, mem_universalFinset_iff] at hv ⊢
    intro y hy
    have hadj := φ.map_rel_iff.mpr (hv fun h ↦ hy (by rw [h, φ.apply_symm_apply]))
    rwa [φ.apply_symm_apply] at hadj
  · refine ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩
    rw [mem_coe, mem_universalFinset_iff] at hw ⊢
    intro x hx
    have hadj := φ.symm.map_rel_iff.mpr (hw fun h ↦ hx (by rw [h, φ.symm_apply_apply]))
    rwa [φ.symm_apply_apply] at hadj
/-- Every vertex of the complete graph `⊤` is dominating. -/
@[simp]
theorem universalFinset_top [Fintype V] : universalFinset (⊤ : SimpleGraph V) = univ := by
  ext v; simp only [mem_universalFinset_iff, mem_univ, iff_true]; exact fun _ h ↦ h

/-- For `3 ≤ t`, `starGraph r` on `Fin t` has `{r}` as its unique dominating vertex. -/
theorem card_universalFinset_starGraph_of_three_le {t : ℕ} (ht : 3 ≤ t) (r : Fin t) :
    #(universalFinset (starGraph r)) = 1 := by
  suffices universalFinset (starGraph r) = {r} by rw [this, card_singleton]
  ext v; rw [mem_universalFinset_iff, mem_singleton]
  refine ⟨fun hv ↦ ?_, fun h ↦ h ▸ isUniversal_starGraph_self⟩
  by_contra hvr
  have hcard : #(univ \ ({r, v} : Finset (Fin t))) = t - 2 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_pair (Ne.symm hvr)]
  obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < #(univ \ ({r, v} : Finset (Fin t))))
  rw [mem_sdiff, mem_insert, mem_singleton, not_or] at hw
  exact ((starGraph_adj.mp (hv fun hvw ↦ hw.2.2 hvw.symm)).2).elim hvr hw.2.1

/-- On `Fin 2`, both vertices of `starGraph r` are dominating. -/
theorem card_universalFinset_starGraph_two (r : Fin 2) :
    #(universalFinset (starGraph r)) = 2 := by
  suffices universalFinset (starGraph r) = univ by rw [this, card_univ, Fintype.card_fin]
  ext v; rw [mem_universalFinset_iff]; refine ⟨fun _ ↦ mem_univ v, fun _ w hvw ↦ ?_⟩
  fin_cases r <;> fin_cases v <;> fin_cases w <;> simp_all

/-! ### 2. Common Degree (`commonDegree`) -/

/-- The common degree $\mathrm{cd}_G(S) = |N_G(S)|$ of a vertex subset `S : Finset V`. -/
def commonDegree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  #(G.commonNeighborsFinset S)

/-- Definitional unfolding of `commonDegree`. -/
theorem commonDegree_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    commonDegree G S = #(G.commonNeighborsFinset S) := by rfl

/-- `S` and its common neighborhood `G.commonNeighborsFinset S` are disjoint. -/
theorem disjoint_commonNeighborsFinset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : Disjoint S (G.commonNeighborsFinset S) :=
  disjoint_right.mpr fun u hu huS ↦
    G.loopless.irrefl u ((G.mem_commonNeighborsFinset.mp hu) u huS)

private lemma commonNeighborsFinset_singleton_eq [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : G.commonNeighborsFinset {v} = G.neighborFinset v := by
  ext u; simp [G.mem_commonNeighborsFinset, mem_neighborFinset]

/-- The common degree of a singleton `{v}` equals `G.degree v`. -/
@[simp]
theorem commonDegree_singleton [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    commonDegree G {v} = G.degree v := by
  rw [commonDegree_def, commonNeighborsFinset_singleton_eq, card_neighborFinset_eq_degree]

/-- For any subset `S ⊆ universalFinset G`, the common neighborhood of `S` is `univ \ S`. -/
theorem commonNeighborsFinset_of_subset_universalFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (hS : S ⊆ universalFinset G) :
    G.commonNeighborsFinset S = univ \ S := by
  ext u
  rw [G.mem_commonNeighborsFinset, mem_sdiff, and_iff_right (mem_univ u)]
  exact ⟨fun h huS ↦ G.loopless.irrefl u (h u huS), fun huS v hvS ↦
    (mem_universalFinset_iff.mp (hS hvS)) fun hvu ↦ huS (hvu ▸ hvS)⟩

/-! ### 3. Dominating-Vertex Deletion (`dropUniversalVerts`) -/

/-- Removing equal-cardinality subsets `U₁, U₂ ⊆ H.universalVerts` from a finite graph `H` yields
isomorphic induced subgraphs `H.induce U₁ᶜ ≃g H.induce U₂ᶜ`. -/
noncomputable def induceComplUniversalIso [Finite W] {H : SimpleGraph W}
    {U₁ U₂ : Set W} (hU₁ : U₁ ⊆ H.universalVerts) (hU₂ : U₂ ⊆ H.universalVerts)
    (hcard : U₁.ncard = U₂.ncard) : H.induce U₁ᶜ ≃g H.induce U₂ᶜ := by
  classical
  let _ := Fintype.ofFinite W
  have hsdiff_eq : (U₂ \ U₁).ncard = (U₁ \ U₂).ncard := by
    have h1 := Set.ncard_inter_add_ncard_sdiff_eq_ncard U₁ U₂
    have h2 := Set.ncard_inter_add_ncard_sdiff_eq_ncard U₂ U₁
    rw [Set.inter_comm] at h1; omega
  let β : ↥(U₂ \ U₁) ≃ ↥(U₁ \ U₂) := Fintype.equivOfCardEq (by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
      Nat.card_coe_set_eq, hsdiff_eq])
  let g : ↥U₁ᶜ → ↥U₂ᶜ := fun x ↦
    if hx : x.1 ∈ U₂ then ⟨(β ⟨x.1, hx, x.2⟩).1, (β ⟨x.1, hx, x.2⟩).2.2⟩ else ⟨x.1, hx⟩
  let gInv : ↥U₂ᶜ → ↥U₁ᶜ := fun y ↦
    if hy : y.1 ∈ U₁ then ⟨(β.symm ⟨y.1, hy, y.2⟩).1, (β.symm ⟨y.1, hy, y.2⟩).2.2⟩ else ⟨y.1, hy⟩
  let e : ↥U₁ᶜ ≃ ↥U₂ᶜ :=
    { toFun := g, invFun := gInv
      left_inv := fun x ↦ by
        dsimp only [g, gInv]; split_ifs with hx h1 h2
        · simp
        · exact absurd (β ⟨x.1, hx, x.2⟩).2.1 h1
        · exact absurd h2 x.2
        · rfl
      right_inv := fun y ↦ by
        dsimp only [g, gInv]; split_ifs with hy h1 h2
        · simp
        · exact absurd (β.symm ⟨y.1, hy, y.2⟩).2.1 h1
        · exact absurd h2 y.2
        · rfl }
  refine { toEquiv := e, map_rel_iff' := fun {x y} ↦ ?_ }
  by_cases hxy : x = y
  · subst hxy; simp
  · have hxne : x.1 ≠ y.1 := Subtype.coe_ne_coe.mpr hxy
    have hene : (e x).1 ≠ (e y).1 := Subtype.coe_ne_coe.mpr (e.injective.ne hxy)
    change H.Adj (g x).1 (g y).1 ↔ H.Adj x.1 y.1
    by_cases hx2 : x.1 ∈ U₂
    · have hgx : (g x).1 ∈ U₁ := by dsimp only [g]; split_ifs; exact (β ⟨x.1, hx2, x.2⟩).2.1
      exact iff_of_true (hU₁ hgx hene) (hU₂ hx2 hxne)
    · by_cases hy2 : y.1 ∈ U₂
      · have hgy : (g y).1 ∈ U₁ := by dsimp only [g]; split_ifs; exact (β ⟨y.1, hy2, y.2⟩).2.1
        exact iff_of_true ((hU₁ hgy hene.symm).symm) ((hU₂ hy2 hxne.symm).symm)
      · rw [show (g x).1 = x.1 by dsimp only [g]; split_ifs; rfl,
          show (g y).1 = y.1 by dsimp only [g]; split_ifs; rfl]

private lemma card_fin_sub_eq_card_compl [Fintype W] {u : ℕ} {U : Set W}
    [Fintype ↥Uᶜ] (hc : U.ncard = u) :
    Fintype.card (Fin (Fintype.card W - u)) = Fintype.card ↥Uᶜ := by
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card (α := ↥Uᶜ), Nat.card_coe_set_eq,
    Set.ncard_compl, Nat.card_eq_fintype_card, hc]

/-- The graph $H^{\downarrow u}$ obtained by deleting `u` dominating vertices from `H`, realized
on `Fin (Fintype.card W - u)` (and equal to `⊥` if `H` has fewer than `u` dominating vertices). -/
noncomputable def dropUniversalVerts [Fintype W] (H : SimpleGraph W) (u : ℕ) :
    SimpleGraph (Fin (Fintype.card W - u)) := by
  classical
  exact if h : ∃ U : Set W, U ⊆ H.universalVerts ∧ U.ncard = u then
    (H.induce (h.choose)ᶜ).comap
      (Fintype.equivOfCardEq (card_fin_sub_eq_card_compl h.choose_spec.2)) else ⊥

/-- For any `U ⊆ H.universalVerts` with `U.ncard = u`, `dropUniversalVerts H u ≃g H.induce Uᶜ`. -/
noncomputable def dropUniversalVertsIsoInduceCompl [Fintype W] {H : SimpleGraph W} {u : ℕ}
    {U : Set W} (hU : U ⊆ H.universalVerts) (hc : U.ncard = u) :
    dropUniversalVerts H u ≃g H.induce Uᶜ := by
  classical
  have hex : ∃ U' : Set W, U' ⊆ H.universalVerts ∧ U'.ncard = u := ⟨U, hU, hc⟩
  let e : Fin (Fintype.card W - u) ≃ ↥(hex.choose)ᶜ :=
    Fintype.equivOfCardEq (card_fin_sub_eq_card_compl hex.choose_spec.2)
  have heq : dropUniversalVerts H u = (H.induce (hex.choose)ᶜ).comap e := by
    change (if h : ∃ U' : Set W, U' ⊆ H.universalVerts ∧ U'.ncard = u then _ else ⊥) = _
    split_ifs; rfl
  let iso1 : dropUniversalVerts H u ≃g H.induce (hex.choose)ᶜ :=
    { toEquiv := e, map_rel_iff' := fun {_ _} ↦ by rw [heq]; rfl }
  exact iso1.trans
    (induceComplUniversalIso hex.choose_spec.1 hU (hex.choose_spec.2.trans hc.symm))

/-- `Finset` form of `dropUniversalVertsIsoInduceCompl` for `U ⊆ universalFinset H`, `#U = u`. -/
noncomputable def dropUniversalVertsIsoInduceComplFinset [Fintype W] {H : SimpleGraph W} {u : ℕ}
    {U : Finset W} (hU : U ⊆ universalFinset H) (hc : #U = u) :
    dropUniversalVerts H u ≃g H.induce (U : Set W)ᶜ :=
  dropUniversalVertsIsoInduceCompl (coe_universalFinset H ▸ Finset.coe_subset.mpr hU)
    (by rw [Set.ncard_coe_finset, hc])

/-- Deleting `u` dominating vertices (`u ≤ t`) from `K_t` yields `K_{t - u}`. -/
noncomputable def dropUniversalVertsTopIso {t u : ℕ} (hu : u ≤ t) :
    dropUniversalVerts (⊤ : SimpleGraph (Fin t)) u ≃g (⊤ : SimpleGraph (Fin (t - u))) := by
  let U : Finset (Fin t) := univ.filter fun i : Fin t ↦ i.val < u
  have hU_sub : U ⊆ universalFinset (⊤ : SimpleGraph (Fin t)) := by simp
  have hU_card : #U = u := (card_nbij (fun k : Fin u ↦ (⟨k.val, k.isLt.trans_le hu⟩ : Fin t))
    (fun k _ ↦ mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, k.isLt⟩))
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) fun i hi ↦
      ⟨⟨i.val, (mem_filter.mp (mem_coe.mp hi)).2⟩, mem_coe.mpr (mem_univ _), rfl⟩).symm.trans
    (Fintype.card_fin u)
  let e : ↥(U : Set (Fin t))ᶜ ≃ Fin (t - u) := Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_compl, Nat.card_fin,
      Set.ncard_coe_finset, hU_card])
  exact (dropUniversalVertsIsoInduceComplFinset hU_sub hU_card).trans
    { toEquiv := e, map_rel_iff' := fun {_ _} ↦ by simp [e.injective.eq_iff, Subtype.ext_iff] }

/-- For `u ≤ t`, `K_{t - u}` contains exactly `1` copy of `K_t^{\downarrow u}`. -/
@[simp]
theorem copyCount_dropUniversalVerts_top {t u : ℕ} (hu : u ≤ t) :
    (⊤ : SimpleGraph (Fin (t - u))).copyCount
      (dropUniversalVerts (⊤ : SimpleGraph (Fin t)) u) = 1 := by
  rw [copyCount_iso_congr .refl (dropUniversalVertsTopIso hu),
    SimpleGraph.copyCount_top_eq_card_cliqueFinset, PaperLib.SimpleGraph.card_cliqueFinset_top,
    Fintype.card_fin, Nat.choose_self]

/-- Deleting one dominating vertex from `starGraph r` on `Fin t` yields `⊥`. -/
noncomputable def dropUniversalVertsStarGraphOneIso {t : ℕ} (r : Fin t) :
    dropUniversalVerts (starGraph r) 1 ≃g (⊥ : SimpleGraph (Fin (t - 1))) := by
  let e : ↥({r} : Set (Fin t))ᶜ ≃ Fin (t - 1) := Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_compl, Nat.card_fin,
      Set.ncard_singleton])
  refine (dropUniversalVertsIsoInduceCompl
    (Set.singleton_subset_iff.mpr isUniversal_starGraph_self)
    (Set.ncard_singleton r)).trans { toEquiv := e, map_rel_iff' := fun {a b} ↦ ?_ }
  simp only [bot_adj, comap_adj, Function.Embedding.coe_subtype, starGraph_adj, false_iff,
    not_and, not_or]; exact fun _ ↦ ⟨a.2, b.2⟩

/-- If `1 ≤ #(universalFinset H)` and `∀ c : W, H ≠ starGraph c`, then `dropUniversalVerts H 1`
contains at least one edge. -/
theorem exists_adj_dropUniversalVerts_one_of_not_starGraph [Fintype W] {H : SimpleGraph W}
    (hdom : 1 ≤ #(universalFinset H)) (hnot : ∀ c : W, H ≠ starGraph c) :
    ∃ x y : Fin (Fintype.card W - 1), (dropUniversalVerts H 1).Adj x y := by
  obtain ⟨c, hc_mem⟩ := card_pos.mp (by omega : 0 < #(universalFinset H))
  have hc : H.IsUniversal c := mem_universalFinset_iff.mp hc_mem
  have hle : starGraph c ≤ H := fun u v huv ↦ by
    rcases starGraph_adj.mp huv with ⟨hne, rfl | rfl⟩; exacts [hc hne, (hc hne.symm).symm]
  have hnot_le : ¬ (∀ ⦃a b : W⦄, H.Adj a b → (starGraph c).Adj a b) :=
    fun hge ↦ hnot c (le_antisymm hge hle)
  push Not at hnot_le; obtain ⟨a, b, hab, hnab⟩ := hnot_le
  have hac : a ≠ c := fun h ↦ hnab (starGraph_adj.mpr ⟨H.ne_of_adj hab, .inl h⟩)
  have hbc : b ≠ c := fun h ↦ hnab (starGraph_adj.mpr ⟨H.ne_of_adj hab, .inr h⟩)
  let iso := dropUniversalVertsIsoInduceCompl (H := H) (u := 1) (U := {c})
    (Set.singleton_subset_iff.mpr hc) (Set.ncard_singleton c)
  exact ⟨iso.symm ⟨a, hac⟩, iso.symm ⟨b, hbc⟩, iso.symm.map_rel_iff.mpr hab⟩

/-! ### 4. Unlabelled Subgraph Copies (`subgraphCopies`) -/

/-- The finset $\mathcal{H}(G)$ of subgraphs of a finite graph `G` isomorphic to `H`. -/
noncomputable def subgraphCopies [Fintype V] (G : SimpleGraph V) (H : SimpleGraph W) :
    Finset G.Subgraph := by
  classical exact univ.filter fun T ↦ Nonempty (H ≃g T.coe)

/-- Membership in `subgraphCopies G H` holds if and only if `Nonempty (H ≃g T.coe)`. -/
@[simp, grind =]
theorem mem_subgraphCopies_iff [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W}
    {T : G.Subgraph} : T ∈ subgraphCopies G H ↔ Nonempty (H ≃g T.coe) := by
  classical simp [subgraphCopies]

/-- The cardinality of `subgraphCopies G H` equals `G.copyCount H`. -/
theorem card_subgraphCopies_eq_copyCount [Fintype V] (G : SimpleGraph V) (H : SimpleGraph W) :
    #(subgraphCopies G H) = G.copyCount H := by rfl

/-- Bijection between `subgraphCopies G (⊤ : SimpleGraph (Fin t))` and `G.cliqueFinset t`. -/
noncomputable def subgraphCopiesTopEquivCliqueFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) :
    subgraphCopies G (⊤ : SimpleGraph (Fin t)) ≃ G.cliqueFinset t := by
  classical
  refine
    { toFun := fun ⟨T, hT⟩ ↦ ⟨T.verts.toFinset, ?_⟩
      invFun := fun ⟨S, hS⟩ ↦ ⟨(⊤ : G.Subgraph).induce (S : Set V), ?_⟩
      left_inv := fun ⟨T, hT⟩ ↦ ?_
      right_inv := fun ⟨S, _⟩ ↦ by ext v; simp }
  · obtain ⟨φ⟩ := mem_subgraphCopies_iff.mp hT
    rw [G.mem_cliqueFinset_iff, G.isNClique_iff]
    refine ⟨fun u hu v hv huv ↦ ?_, ?_⟩
    · rw [mem_coe, Set.mem_toFinset] at hu hv
      have hne : (⟨u, hu⟩ : T.verts) ≠ ⟨v, hv⟩ := Subtype.coe_ne_coe.mp huv
      have hadj_top : (⊤ : SimpleGraph (Fin t)).Adj (φ.symm ⟨u, hu⟩) (φ.symm ⟨v, hv⟩) :=
        φ.symm.injective.ne hne
      exact T.adj_sub (φ.symm.map_rel_iff.mp hadj_top)
    · rw [Set.toFinset_card, ← Fintype.card_congr φ.toEquiv, Fintype.card_fin]
  · rw [mem_subgraphCopies_iff]
    rcases G.isNClique_iff.mp (G.mem_cliqueFinset_iff.mp hS) with ⟨hcl, hcard⟩
    let e : Fin t ≃ ↥(S : Set V) := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
    refine ⟨{ toEquiv := e, map_rel_iff' := fun {i j} ↦ ?_ }⟩
    simp only [Subgraph.coe_adj, Subgraph.induce_adj, Subgraph.top_adj, top_adj]
    exact ⟨fun ⟨_, _, hadj⟩ hij ↦ G.ne_of_adj hadj (congrArg Subtype.val (congrArg e hij)),
      fun hij ↦ ⟨(e i).2, (e j).2, hcl (e i).2 (e j).2
        fun h ↦ hij (e.injective (Subtype.ext h))⟩⟩
  · obtain ⟨φ⟩ := mem_subgraphCopies_iff.mp hT
    refine Subtype.ext <| Subgraph.ext (by simp) (funext fun u ↦ funext fun v ↦ propext ?_)
    simp only [Subgraph.induce_adj, Subgraph.top_adj, mem_coe, Set.mem_toFinset]
    refine ⟨fun ⟨hu, hv, hadj⟩ ↦ ?_, fun h ↦ ⟨T.edge_vert h, T.edge_vert h.symm, T.adj_sub h⟩⟩
    have hne : (⟨u, hu⟩ : T.verts) ≠ ⟨v, hv⟩ := Subtype.coe_ne_coe.mp (G.ne_of_adj hadj)
    have hadj_top : (⊤ : SimpleGraph (Fin t)).Adj (φ.symm ⟨u, hu⟩) (φ.symm ⟨v, hv⟩) :=
      φ.symm.injective.ne hne
    exact φ.symm.map_rel_iff.mp hadj_top

/-- Evaluating `subgraphCopiesTopEquivCliqueFinset` at `T` has underlying set `T.1.verts`. -/
@[simp]
theorem coe_subgraphCopiesTopEquivCliqueFinset_apply [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ)
    (T : subgraphCopies G (⊤ : SimpleGraph (Fin t))) :
    ((subgraphCopiesTopEquivCliqueFinset G t T : Finset V) : Set V) = T.1.verts := by
  classical exact Set.coe_toFinset T.1.verts

/-- Applying `(subgraphCopiesTopEquivCliqueFinset G t).symm` to `S` has vertex set `(S : Set V)`.
-/
@[simp]
theorem subgraphCopiesTopEquivCliqueFinset_symm_verts [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (S : G.cliqueFinset t) :
    ((subgraphCopiesTopEquivCliqueFinset G t).symm S).1.verts = ((S : Finset V) : Set V) := by
  rfl

/-! ### 5. Subgraph Dominating Finset and Star Degree Parameters -/

/-- The finset $\mathrm{Dom}(T) \subseteq V$ of vertices of `T : G.Subgraph` dominating `T.coe`.
-/
noncomputable def subgraphDomFinset [Fintype V] {G : SimpleGraph V} (T : G.Subgraph) :
    Finset V := by
  classical exact (universalFinset T.coe).map (Function.Embedding.subtype _)

/-- Membership in `subgraphDomFinset T` holds iff `v ∈ T.verts` and `v` is universal in
`T.coe`. -/
@[simp, grind =]
theorem mem_subgraphDomFinset_iff [Fintype V] {G : SimpleGraph V} {T : G.Subgraph} {v : V} :
    v ∈ subgraphDomFinset T ↔ ∃ hv : v ∈ T.verts, T.coe.IsUniversal ⟨v, hv⟩ := by
  classical simp [subgraphDomFinset]

/-- Every vertex in `subgraphDomFinset T` belongs to `T.verts`. -/
theorem subgraphDomFinset_subset_verts [Fintype V] {G : SimpleGraph V} (T : G.Subgraph) :
    (subgraphDomFinset T : Set V) ⊆ T.verts := fun _ hv ↦ (mem_subgraphDomFinset_iff.mp hv).1

/-- Any vertex `v ∈ subgraphDomFinset T` is `T`-adjacent to every other vertex of `T.verts`. -/
theorem adj_of_mem_subgraphDomFinset [Fintype V] {G : SimpleGraph V} {T : G.Subgraph} {v w : V}
    (hv : v ∈ subgraphDomFinset T) (hw : w ∈ T.verts) (hne : v ≠ w) : T.Adj v w := by
  obtain ⟨hvT, huniv⟩ := mem_subgraphDomFinset_iff.mp hv
  exact @huniv ⟨w, hw⟩ fun h ↦ hne (congrArg Subtype.val h)

/-- For every copy `T ∈ subgraphCopies G H`, `#(subgraphDomFinset T) = #(universalFinset H)`. -/
theorem card_subgraphDomFinset_eq_of_mem_subgraphCopies [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {T : G.Subgraph} (hT : T ∈ subgraphCopies G H) :
    #(subgraphDomFinset T) = #(universalFinset H) := by
  classical
  obtain ⟨φ⟩ := mem_subgraphCopies_iff.mp hT
  change #((universalFinset T.coe).map (Function.Embedding.subtype _)) = _
  rw [card_map]; exact (card_universalFinset_congr φ).symm

/-- When every vertex of `H` is universal, `(subgraphDomFinset T : Set V) = T.verts`. -/
theorem coe_subgraphDomFinset_eq_verts_of_forall_isUniversal [Fintype V] {G : SimpleGraph V}
    {H : SimpleGraph W} (hH : ∀ w : W, H.IsUniversal w) {T : G.Subgraph}
    (hT : T ∈ subgraphCopies G H) : (subgraphDomFinset T : Set V) = T.verts := by
  obtain ⟨φ⟩ := mem_subgraphCopies_iff.mp hT; ext v; rw [mem_coe, mem_subgraphDomFinset_iff]
  exact ⟨fun ⟨hv, _⟩ ↦ hv, fun hv ↦ ⟨hv, fun {_} hne ↦
    φ.symm.map_rel_iff.mp (hH (φ.symm ⟨v, hv⟩) (φ.symm.injective.ne hne))⟩⟩

/-- Under `subgraphCopiesTopEquivCliqueFinset`, `subgraphDomFinset` equals the `t`-clique. -/
@[simp]
theorem subgraphDomFinset_eq_subgraphCopiesTopEquivCliqueFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ)
    (T : subgraphCopies G (⊤ : SimpleGraph (Fin t))) :
    subgraphDomFinset T.1 = (subgraphCopiesTopEquivCliqueFinset G t T : Finset V) :=
  Finset.coe_injective <| (coe_subgraphDomFinset_eq_verts_of_forall_isUniversal (fun _ _ h ↦ h)
    T.2).trans (coe_subgraphCopiesTopEquivCliqueFinset_apply G t T).symm

/-- The dominating-star maximum degree $\theta_G(T) = \max\{d_G(v) : v \in \mathrm{Dom}(T)\}$. -/
noncomputable def starMaxDegree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : G.Subgraph) : ℕ := (subgraphDomFinset T).sup fun v ↦ G.degree v

/-- Definitional unfolding of `starMaxDegree`. -/
theorem starMaxDegree_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (T : G.Subgraph) :
    starMaxDegree G T = (subgraphDomFinset T).sup fun v ↦ G.degree v := by rfl

/-- Unrestricted-center star-containment size of `T : G.Subgraph` allowing any `v ∈ T.verts`. -/
noncomputable def starContainmentSize (G : SimpleGraph V) (T : G.Subgraph) : ℕ :=
  sSup {k : ℕ | ∃ v ∈ T.verts, ∃ S : G.Subgraph,
    T.verts ⊆ S.verts ∧ S.verts ⊆ insert v (G.neighborSet v) ∧
      Nonempty (starGraph (0 : Fin (k + 1)) ≃g S.coe)}

/-- Definitional unfolding of `starContainmentSize`. -/
theorem starContainmentSize_def (G : SimpleGraph V) (T : G.Subgraph) :
    starContainmentSize G T = sSup {k : ℕ | ∃ v ∈ T.verts, ∃ S : G.Subgraph,
      T.verts ⊆ S.verts ∧ S.verts ⊆ insert v (G.neighborSet v) ∧
        Nonempty (starGraph (0 : Fin (k + 1)) ≃g S.coe)} := by rfl

private lemma star_set_le_degree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} {k : ℕ} {S : G.Subgraph} (hsub : S.verts ⊆ insert v (G.neighborSet v))
    (hiso : Nonempty (starGraph (0 : Fin (k + 1)) ≃g S.coe)) : k ≤ G.degree v := by
  classical
  obtain ⟨φ⟩ := hiso
  have hcardS : S.verts.ncard = k + 1 := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← Fintype.card_congr φ.toEquiv,
      Fintype.card_fin]
  have hle := Set.ncard_le_ncard hsub
  have hfin : (G.neighborSet v).toFinset = G.neighborFinset v := by
    ext x; simp [mem_neighborFinset]
  rw [Set.ncard_insert_of_notMem (fun h ↦ G.loopless.irrefl v h),
    ← Set.coe_toFinset (G.neighborSet v), Set.ncard_coe_finset, hfin,
    card_neighborFinset_eq_degree] at hle
  omega

private lemma bddAbove_starContainmentSize_set [Finite V] (G : SimpleGraph V) (T : G.Subgraph) :
    BddAbove {k : ℕ | ∃ v ∈ T.verts, ∃ S : G.Subgraph,
      T.verts ⊆ S.verts ∧ S.verts ⊆ insert v (G.neighborSet v) ∧
        Nonempty (starGraph (0 : Fin (k + 1)) ≃g S.coe)} := by
  classical
  let _ := Fintype.ofFinite V
  exact ⟨Fintype.card V, fun _ ⟨v, _, _, _, hsub, hiso⟩ ↦
    (star_set_le_degree hsub hiso).trans (G.degree_lt_card_verts v).le⟩

private lemma exists_star_subgraph_of_mem_dom [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {T : G.Subgraph} {v : V} (hv : v ∈ subgraphDomFinset T) :
    ∃ S : G.Subgraph, T.verts ⊆ S.verts ∧ S.verts ⊆ insert v (G.neighborSet v) ∧
      Nonempty (starGraph (0 : Fin (G.degree v + 1)) ≃g S.coe) := by
  classical
  let S : G.Subgraph :=
    { verts := insert v (G.neighborSet v)
      Adj := fun x y ↦ (x = v ∧ G.Adj v y) ∨ (y = v ∧ G.Adj x v)
      adj_sub := fun {x y} h ↦ h.elim (fun ⟨hx, ha⟩ ↦ hx ▸ ha) fun ⟨hy, ha⟩ ↦ hy ▸ ha
      edge_vert := fun {x y} h ↦ h.elim (fun ⟨hx, _⟩ ↦ by rw [hx]; exact Set.mem_insert v _)
        fun ⟨_, ha⟩ ↦ Set.mem_insert_of_mem v ha.symm
      symm := ⟨fun x y h ↦ h.elim (fun ⟨hx, ha⟩ ↦ .inr ⟨hx, ha.symm⟩)
        fun ⟨hy, ha⟩ ↦ .inl ⟨hy, ha.symm⟩⟩ }
  refine ⟨S, fun w hw ↦ if hvw : w = v then hvw ▸ Set.mem_insert v _
      else Set.mem_insert_of_mem v (T.adj_sub (adj_of_mem_subgraphDomFinset hv hw (Ne.symm hvw))),
    fun _ h ↦ h, ?_⟩
  have hcardN : Fintype.card ↥(G.neighborSet v) = G.degree v := G.card_neighborSet_eq_degree v
  let eN : Fin (G.degree v) ≃ ↥(G.neighborSet v) := (Fintype.equivFinOfCardEq hcardN).symm
  have heN_adj : ∀ i : Fin (G.degree v), G.Adj v (eN i).1 := fun i ↦ (eN i).2
  let toS : Fin (G.degree v + 1) → S.verts :=
    Fin.cases ⟨v, Set.mem_insert v _⟩ fun i ↦ ⟨(eN i).1, Set.mem_insert_of_mem v (eN i).2⟩
  have hinj : Function.Injective toS := fun x y hxy ↦ by
    have hval := congrArg Subtype.val hxy
    rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨i, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ y with rfl | ⟨j, rfl⟩
    · rfl
    · simp only [toS, Fin.cases_zero, Fin.cases_succ] at hval
      have hadj := heN_adj j; rw [← hval] at hadj; exact absurd hadj (G.loopless.irrefl v)
    · simp only [toS, Fin.cases_zero, Fin.cases_succ] at hval
      have hadj := heN_adj i; rw [hval] at hadj; exact absurd hadj (G.loopless.irrefl v)
    · simp only [toS, Fin.cases_succ] at hval
      exact congrArg Fin.succ (eN.injective (Subtype.ext hval))
  have hcardS : Fintype.card S.verts = Fintype.card (Fin (G.degree v + 1)) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
      Set.ncard_insert_of_notMem (fun h ↦ G.loopless.irrefl v h),
      ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, hcardN, add_comm]
  let e : Fin (G.degree v + 1) ≃ S.verts := Equiv.ofBijective toS
    ((Fintype.bijective_iff_injective_and_card toS).mpr ⟨hinj, hcardS.symm⟩)
  refine ⟨{ toEquiv := e, map_rel_iff' := fun {x y} ↦ ?_ }⟩
  change ((toS x).1 = v ∧ G.Adj v (toS y).1) ∨ ((toS y).1 = v ∧ G.Adj (toS x).1 v) ↔
    (starGraph (0 : Fin (G.degree v + 1))).Adj x y
  rw [starGraph_adj]
  have hne_v : ∀ k : Fin (G.degree v), (eN k).1 ≠ v := fun k h ↦ by
    have hadj := heN_adj k; rw [h] at hadj; exact G.loopless.irrefl v hadj
  rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨i, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ y with rfl | ⟨j, rfl⟩
  · simp [toS]
  · simp [toS, heN_adj j, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero j)]
  · simp [toS, (heN_adj i).symm, Fin.succ_ne_zero]
  · simp [toS, hne_v i, hne_v j, Fin.succ_ne_zero]

private def starDomSet [Fintype V] (G : SimpleGraph V) (T : G.Subgraph) : Set ℕ :=
  {k : ℕ | ∃ v ∈ subgraphDomFinset T, ∃ S : G.Subgraph,
    T.verts ⊆ S.verts ∧ S.verts ⊆ insert v (G.neighborSet v) ∧
      Nonempty (starGraph (0 : Fin (k + 1)) ≃g S.coe)}

/-- `starMaxDegree G T` equals the supremum of star leaf-counts `k` over stars `S ⊆ G` centered
at a dominating vertex `v ∈ subgraphDomFinset T` with
`T.verts ⊆ S.verts ⊆ insert v (G.neighborSet v)`. -/
theorem starMaxDegree_eq_sSup_starGraph [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : G.Subgraph) :
    starMaxDegree G T = sSup {k : ℕ | ∃ v ∈ subgraphDomFinset T, ∃ S : G.Subgraph,
      T.verts ⊆ S.verts ∧ S.verts ⊆ insert v (G.neighborSet v) ∧
        Nonempty (starGraph (0 : Fin (k + 1)) ≃g S.coe)} := by
  change starMaxDegree G T = sSup (starDomSet G T)
  by_cases hne : (subgraphDomFinset T).Nonempty
  · obtain ⟨v₀, hv₀, hsup⟩ := exists_mem_eq_sup (subgraphDomFinset T) hne (fun v ↦ G.degree v)
    have hmem₀ : G.degree v₀ ∈ starDomSet G T := ⟨v₀, hv₀, exists_star_subgraph_of_mem_dom G hv₀⟩
    have hbddA : BddAbove (starDomSet G T) := (bddAbove_starContainmentSize_set G T).mono
      fun _ h ↦ by rcases h with ⟨v, hv, hS⟩; exact ⟨v, subgraphDomFinset_subset_verts T hv, hS⟩
    rw [starMaxDegree_def, hsup]
    exact le_antisymm (le_csSup hbddA hmem₀) (csSup_le ⟨_, hmem₀⟩ fun _ h ↦ by
      rcases h with ⟨v, hv, _, _, hsub, hiso⟩
      exact (star_set_le_degree hsub hiso).trans (hsup ▸ le_sup (f := fun u ↦ G.degree u) hv))
  · have hemp : subgraphDomFinset T = ∅ := not_nonempty_iff_eq_empty.mp hne
    have hA : starDomSet G T = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, hv, _⟩ ↦
      notMem_empty _ (hemp ▸ hv)
    rw [starMaxDegree_def, hemp, sup_empty, hA, csSup_empty]

/-- Dominating-center star degree is at most unrestricted-center star containment size. -/
theorem starMaxDegree_le_starContainmentSize [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : G.Subgraph) : starMaxDegree G T ≤ starContainmentSize G T := by
  rw [starMaxDegree_eq_sSup_starGraph, starContainmentSize_def]; change sSup (starDomSet G T) ≤ _
  by_cases hA : (starDomSet G T).Nonempty
  · exact csSup_le_csSup (bddAbove_starContainmentSize_set G T) hA
      fun _ h ↦ by rcases h with ⟨v, hv, hS⟩; exact ⟨v, subgraphDomFinset_subset_verts T hv, hS⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hA, csSup_empty]; exact Nat.zero_le _

/-- Whenever every vertex of `H` is universal, `starMaxDegree G T = starContainmentSize G T` for
every `T ∈ subgraphCopies G H`. -/
theorem starMaxDegree_eq_starContainmentSize_of_forall_isUniversal [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {H : SimpleGraph W} (hH : ∀ w : W, H.IsUniversal w) {T : G.Subgraph}
    (hT : T ∈ subgraphCopies G H) : starMaxDegree G T = starContainmentSize G T := by
  rw [starMaxDegree_eq_sSup_starGraph, starContainmentSize_def]
  have hdom := coe_subgraphDomFinset_eq_verts_of_forall_isUniversal hH hT
  congr 1; ext k; exact exists_congr fun _ ↦ and_congr_left fun _ ↦ by rw [← hdom, mem_coe]

/-- Specialization of `starMaxDegree_eq_starContainmentSize_of_forall_isUniversal` to `K_t`. -/
theorem starMaxDegree_eq_starContainmentSize_of_mem_subgraphCopies_top [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} {T : G.Subgraph}
    (hT : T ∈ subgraphCopies G (⊤ : SimpleGraph (Fin t))) :
    starMaxDegree G T = starContainmentSize G T :=
  starMaxDegree_eq_starContainmentSize_of_forall_isUniversal G (fun _ _ h ↦ h) hT

/-! ### 6. Localized Star Weights and Monotonicity -/

/-- Auxiliary scalar star weight $1 / \binom{\theta - u + 1}{t - u}$. -/
noncomputable def starAuxWeight (t u θ : ℕ) : ℝ := 1 / ((θ - u + 1).choose (t - u) : ℝ)

/-- Definitional unfolding of `starAuxWeight`. -/
theorem starAuxWeight_def (t u θ : ℕ) :
    starAuxWeight t u θ = 1 / ((θ - u + 1).choose (t - u) : ℝ) := by rfl

/-- Localized star weight $s^u_G(T) = 1 / \binom{\theta_G(T) - u + 1}{t - u}$. -/
noncomputable def starWeight [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (t u : ℕ)
    (T : G.Subgraph) : ℝ := starAuxWeight t u (starMaxDegree G T)

/-- Definitional unfolding of `starWeight`. -/
theorem starWeight_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (t u : ℕ)
    (T : G.Subgraph) : starWeight G t u T = starAuxWeight t u (starMaxDegree G T) := by rfl

/-- Every copy `T ∈ subgraphCopies G H` of a `t`-vertex graph `H` with `1 ≤ #(universalFinset H)`
satisfies `t - 1 ≤ starMaxDegree G T`. -/
theorem sub_one_le_starMaxDegree [Fintype V] [Fintype W] (G : SimpleGraph V) [DecidableRel G.Adj]
    {H : SimpleGraph W} {t : ℕ} (ht : Fintype.card W = t) (hdom : 1 ≤ #(universalFinset H))
    {T : G.Subgraph} (hT : T ∈ subgraphCopies G H) : t - 1 ≤ starMaxDegree G T := by
  classical
  have hcard_dom := card_subgraphDomFinset_eq_of_mem_subgraphCopies hT
  obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < #(subgraphDomFinset T))
  obtain ⟨φ⟩ := mem_subgraphCopies_iff.mp hT
  have hcardT : #T.verts.toFinset = t := by
    rw [Set.toFinset_card, ← Fintype.card_congr φ.toEquiv, ht]
  have hvT : v ∈ T.verts.toFinset := Set.mem_toFinset.mpr (subgraphDomFinset_subset_verts T hv)
  have hsub : T.verts.toFinset.erase v ⊆ G.neighborFinset v := fun w hw ↦ by
    rcases mem_erase.mp hw with ⟨hne, hwT⟩
    exact (G.mem_neighborFinset v w).mpr
      (T.adj_sub (adj_of_mem_subgraphDomFinset hv (Set.mem_toFinset.mp hwT) hne.symm))
  have hdeg : t - 1 ≤ G.degree v := by
    rw [← card_neighborFinset_eq_degree, ← hcardT, ← card_erase_of_mem hvT]
    exact card_le_card hsub
  exact hdeg.trans (le_sup (f := fun u ↦ G.degree u) hv)

/-- For `1 ≤ u ≤ t` and `t - 1 ≤ θ`, `(θ - u + 1).choose (t - u)` is strictly positive. -/
theorem starAuxWeight_denom_pos {t u θ : ℕ} (hu1 : 1 ≤ u) (hut : u ≤ t) (hθ : t - 1 ≤ θ) :
    0 < (θ - u + 1).choose (t - u) :=
  (eq_or_lt_of_le hut).elim (fun h ↦ by subst h; simp) fun _ ↦ Nat.choose_pos (by omega)

/-- For `1 ≤ u ≤ t` and `t - 1 ≤ θ`, `starAuxWeight t u θ` is strictly positive. -/
theorem starAuxWeight_pos {t u θ : ℕ} (hu1 : 1 ≤ u) (hut : u ≤ t) (hθ : t - 1 ≤ θ) :
    0 < starAuxWeight t u θ :=
  starAuxWeight_def t u θ ▸
    one_div_pos.mpr (Nat.cast_pos.mpr (starAuxWeight_denom_pos hu1 hut hθ))

/-- For `T ∈ subgraphCopies G H`, `card W = t`, `1 ≤ u ≤ #(universalFinset H)`, `s > 0`. -/
theorem starWeight_pos [Fintype V] [Fintype W] (G : SimpleGraph V) [DecidableRel G.Adj]
    {H : SimpleGraph W} {t u : ℕ} (ht : Fintype.card W = t) (hu1 : 1 ≤ u)
    (hu : u ≤ #(universalFinset H)) {T : G.Subgraph} (hT : T ∈ subgraphCopies G H) :
    0 < starWeight G t u T :=
  starAuxWeight_pos hu1 (hu.trans ((card_le_univ _).trans_eq (by simp [ht])))
    (sub_one_le_starMaxDegree G ht (hu1.trans hu) hT)

/-- For `1 ≤ u ≤ t`, `θ ↦ starAuxWeight t u θ` is antitone on `Set.Ici (t - 1)`. -/
theorem antitoneOn_starAuxWeight {t u : ℕ} (hu1 : 1 ≤ u) (hut : u ≤ t) :
    AntitoneOn (starAuxWeight t u) (Set.Ici (t - 1)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hle; rw [Set.mem_Ici] at hθ₁ hθ₂; rw [starAuxWeight_def, starAuxWeight_def]
  rcases eq_or_lt_of_le hut with rfl | hlt
  · simp
  · refine one_div_le_one_div_of_le
      (Nat.cast_pos.mpr (starAuxWeight_denom_pos hu1 hut hθ₁)) ?_
    exact_mod_cast Nat.choose_le_choose (t - u) (by omega : θ₁ - u + 1 ≤ θ₂ - u + 1)

/-- For `1 ≤ u` and `u < t`, `θ ↦ starAuxWeight t u θ` is strictly decreasing on `Ici (t - 1)`. -/
theorem strictAntiOn_starAuxWeight {t u : ℕ} (hu1 : 1 ≤ u) (hut : u < t) :
    StrictAntiOn (starAuxWeight t u) (Set.Ici (t - 1)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt; rw [Set.mem_Ici] at hθ₁ hθ₂; rw [starAuxWeight_def, starAuxWeight_def]
  refine one_div_lt_one_div_of_lt (Nat.cast_pos.mpr (starAuxWeight_denom_pos hu1 hut.le hθ₁)) ?_
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t - u ≠ 0)
  have hpos_prev : 0 < (θ₁ - u + 1).choose k := Nat.choose_pos (by omega)
  have hpascal : (θ₁ - u + 2).choose (t - u) =
      (θ₁ - u + 1).choose k + (θ₁ - u + 1).choose (t - u) := by
    conv_lhs => rw [show θ₁ - u + 2 = (θ₁ - u + 1) + 1 by omega, hk, Nat.choose_succ_succ]
    rw [← hk]
  exact_mod_cast (by omega : (θ₁ - u + 1).choose (t - u) < (θ₁ - u + 2).choose (t - u)).trans_le
    (Nat.choose_le_choose (t - u) (by omega))

end Papers.arxiv_2301_05678
