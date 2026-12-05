module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Axenovich, "A class of graphs of zero
   Turán density in a hypercube", arXiv:2308.11366 (v1), https://arxiv.org/abs/2308.11366v1 (DOI:
   https://doi.org/10.1017/s0963548324000063; Combinatorics, Probability and Computing, 2024).
   Original paper copyright (c) 2023-2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.PartiteRepresentation
public import PaperLib.Combinatorics.SimpleGraph.Gluing
public import Papers.arxiv_2308_11366.AxenovichGraph

/-!
# Single-Vertex Gluing of Partite Representations and $q$-Fold Bouquets

This module formalizes single-vertex gluing of $k$-partite representations and the $q$-fold
bouquet construction from Maria Axenovich, *"A class of graphs of zero Turán density in a
hypercube"* (`arXiv:2308.11366v1`), proved entirely under standard Lean axioms:

1. **Single-vertex gluing and ambient subgraph unions**: structural characterizations of
   `glue (induceSingletonIso H₁ H₂ v₁ v₂)`, degenerate subsingleton isomorphisms, pasting of
   subgraph copies `glueSingletonCopy`, and the canonical isomorphism `supSubgraphIsoGlue`
   between `(H ⊔ G).coe` and `glue (induceSingletonIso H.coe G.coe ...)` whenever
   `H.verts ∩ G.verts = {v}`.
2. **Gluing $k$-partite representations across a shared top or bottom vertex**: the explicit
   $(2k)$-partite top-top construction `partiteRepGlueTop`, the $k$-partite bottom-bottom
   amalgamation `exists_partiteRep_glue_of_isBot`, and both canonical forms of the single-vertex
   gluing lemma (`hasPartiteRep_glue_of_same_layer` and `hasPartiteRep_sup_subgraph`).
3. **$q$-fold bouquets $F = F_1 \cup \dots \cup F_q$**: `BouquetVertex`, `bouquetGraph`, the
   folding homomorphism `bouquetProjHom`, petal embeddings `bouquetPetalEmb`, pairwise petal
   disjointness off the center and pigeonhole petal selection
   `exists_petal_disjoint_finset_of_card_lt`, connectedness, bipartiteness, inductive
   single-vertex gluing `bouquetGraphSuccIsoGlue`, and `hasPartiteRep_bouquetGraph`.

## Main declarations

- `Papers.arxiv_2308_11366.glueSingletonSubsingletonLeftIso`,
  `Papers.arxiv_2308_11366.glueSingletonSubsingletonRightIso`,
  `Papers.arxiv_2308_11366.glueSingletonCopy`, `Papers.arxiv_2308_11366.supSubgraphIsoGlue`.
- `Papers.arxiv_2308_11366.partiteRepGlueTop`,
  `Papers.arxiv_2308_11366.partiteRepGlueTop_isTop_shared`,
  `Papers.arxiv_2308_11366.exists_partiteRep_glue_of_isBot`,
  `Papers.arxiv_2308_11366.hasKPartiteRep_glue_of_isTop`,
  `Papers.arxiv_2308_11366.hasKPartiteRep_glue_of_isBot`,
  `Papers.arxiv_2308_11366.hasPartiteRep_glue_of_same_layer`,
  `Papers.arxiv_2308_11366.hasPartiteRep_sup_subgraph`.
- `Papers.arxiv_2308_11366.BouquetVertex`, `Papers.arxiv_2308_11366.bouquetCenter`,
  `Papers.arxiv_2308_11366.bouquetPetal`, `Papers.arxiv_2308_11366.bouquetProj`,
  `Papers.arxiv_2308_11366.bouquetGraph`, `Papers.arxiv_2308_11366.bouquetProjHom`,
  `Papers.arxiv_2308_11366.bouquetPetalEmb`,
  `Papers.arxiv_2308_11366.range_bouquetPetalEmb_inter`,
  `Papers.arxiv_2308_11366.exists_petal_disjoint_finset_of_card_lt`,
  `Papers.arxiv_2308_11366.connected_bouquetGraph`,
  `Papers.arxiv_2308_11366.isBipartiteWith_bouquetGraph`,
  `Papers.arxiv_2308_11366.bouquetGraphSuccIsoGlue`,
  `Papers.arxiv_2308_11366.hasPartiteRep_bouquetGraph`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2308.11366v1`):
- Section 2,  (lines 215–235): `partiteRepGlueTop`,
  `exists_partiteRep_glue_of_isBot`, `hasPartiteRep_glue_of_same_layer`, `supSubgraphIsoGlue`,
  `hasPartiteRep_sup_subgraph`.
- Section 2, Proof of  (lines 275, 309–313, union $F = F_1 \cup \dots \cup F_q$
  of $q$ copies sharing a single vertex): `bouquetGraph`, `bouquetPetalEmb`,
  `range_bouquetPetalEmb_inter`, `exists_petal_disjoint_finset_of_card_lt`,
  `connected_bouquetGraph`, `isBipartiteWith_bouquetGraph`, `hasPartiteRep_bouquetGraph`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_11366

open Finset SimpleGraph

/-! ### 1. Single-Vertex Gluing Structural Isomorphisms and Subgraph Unions -/

section SingletonGluing

/-- In `glue (induceSingletonIso H₁ H₂ v₁ v₂)`, the left image of `v₁` equals the right image of
`v₂`. -/
theorem gluingInl_induceSingletonIso_eq_gluingInr {V₁ V₂ : Type*} (H₁ : SimpleGraph V₁)
    (H₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂) :
    gluingInl (induceSingletonIso H₁ H₂ v₁ v₂) v₁ =
      gluingInr (induceSingletonIso H₁ H₂ v₁ v₂) v₂ :=
  (gluingInl_eq_gluingInr_iff _).mpr ⟨rfl, rfl, Subtype.ext rfl⟩

/-- Characterization of cross-component vertex identification in a singleton gluing. -/
theorem gluingInl_induceSingletonIso_eq_gluingInr_iff {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁}
    {H₂ : SimpleGraph V₂} {v₁ x : V₁} {v₂ y : V₂} :
    gluingInl (induceSingletonIso H₁ H₂ v₁ v₂) x =
      gluingInr (induceSingletonIso H₁ H₂ v₁ v₂) y ↔ x = v₁ ∧ y = v₂ := by
  rw [gluingInl_eq_gluingInr_iff]; simp only [Set.mem_singleton_iff]
  exact ⟨fun ⟨hx, hy, _⟩ ↦ ⟨hx, hy⟩, fun ⟨hx, hy⟩ ↦ by subst x y; exact ⟨rfl, rfl, rfl⟩⟩

/-- Cross-component adjacency characterization in a singleton gluing. -/
theorem glue_induceSingletonIso_adj_inl_inr {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁}
    {H₂ : SimpleGraph V₂} {v₁ x : V₁} {v₂ y : V₂} :
    (glue (induceSingletonIso H₁ H₂ v₁ v₂)).Adj
      (gluingInl (induceSingletonIso H₁ H₂ v₁ v₂) x)
      (gluingInr (induceSingletonIso H₁ H₂ v₁ v₂) y) ↔
      (x = v₁ ∧ H₂.Adj v₂ y) ∨ (y = v₂ ∧ H₁.Adj x v₁) := by
  let φ := induceSingletonIso H₁ H₂ v₁ v₂
  by_cases hx : x = v₁
  · subst x; rw [gluingInl_induceSingletonIso_eq_gluingInr, glue_adj_inr_inr]; simp
  · by_cases hy : y = v₂
    · subst y; rw [← gluingInl_induceSingletonIso_eq_gluingInr, glue_adj_inl_inl]; simp [hx]
    · refine ⟨fun h ↦ (not_glue_adj_inl_inr φ hx hy h).elim, ?_⟩
      rintro (⟨rfl, _⟩ | ⟨rfl, _⟩); exacts [(hx rfl).elim, (hy rfl).elim]

/-- Gluing a graph on a subsingleton vertex type `V₁` to `H₂` along a single vertex is
canonically isomorphic to `H₂`. -/
def glueSingletonSubsingletonLeftIso {V₁ V₂ : Type*} [Subsingleton V₁] (H₁ : SimpleGraph V₁)
    (H₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂) :
    glue (induceSingletonIso H₁ H₂ v₁ v₂) ≃g H₂ := by
  let φ := induceSingletonIso H₁ H₂ v₁ v₂
  let fwd : GluingVertex φ → V₂ := Quotient.lift (fun | .inl _ => v₂ | .inr y => y) (by
    rintro (a₁ | b₁) (a₂ | b₂) h
    exacts [rfl, (Set.mem_singleton_iff.mp h.2.1).symm, Set.mem_singleton_iff.mp h.2.1,
      (gluingSetoid_inr_inr φ b₁ b₂).mp h])
  have hleft : Function.LeftInverse (gluingInr φ) fwd := fun u ↦ Quotient.inductionOn u fun
    | .inl a => by
      change gluingInr φ v₂ = gluingInl φ a
      rw [Subsingleton.elim a v₁, gluingInl_induceSingletonIso_eq_gluingInr]
    | .inr _ => rfl
  refine { toFun := fwd, invFun := gluingInr φ, left_inv := hleft, right_inv := fun _ ↦ rfl,
           map_rel_iff' := fun {u w} ↦ ?_ }
  change H₂.Adj (fwd u) (fwd w) ↔ (glue φ).Adj u w
  rw [← glue_adj_inr_inr φ (fwd u) (fwd w), hleft u, hleft w]

/-- Evaluation of `glueSingletonSubsingletonLeftIso` on left vertices. -/
@[simp] theorem glueSingletonSubsingletonLeftIso_inl {V₁ V₂ : Type*} [Subsingleton V₁]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (v₁ x : V₁) (v₂ : V₂) :
    glueSingletonSubsingletonLeftIso H₁ H₂ v₁ v₂
      (gluingInl (induceSingletonIso H₁ H₂ v₁ v₂) x) = v₂ := rfl
/-- Evaluation of `glueSingletonSubsingletonLeftIso` on right vertices. -/
@[simp] theorem glueSingletonSubsingletonLeftIso_inr {V₁ V₂ : Type*} [Subsingleton V₁]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ y : V₂) :
    glueSingletonSubsingletonLeftIso H₁ H₂ v₁ v₂
      (gluingInr (induceSingletonIso H₁ H₂ v₁ v₂) y) = y := rfl

/-- Gluing `H₁` to a graph on a subsingleton vertex type `V₂` along a single vertex is
canonically isomorphic to `H₁`. -/
def glueSingletonSubsingletonRightIso {V₁ V₂ : Type*} [Subsingleton V₂] (H₁ : SimpleGraph V₁)
    (H₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂) :
    glue (induceSingletonIso H₁ H₂ v₁ v₂) ≃g H₁ := by
  let φ := induceSingletonIso H₁ H₂ v₁ v₂
  let fwd : GluingVertex φ → V₁ := Quotient.lift (fun | .inl x => x | .inr _ => v₁) (by
    rintro (a₁ | b₁) (a₂ | b₂) h
    exacts [(gluingSetoid_inl_inl φ a₁ a₂).mp h, Set.mem_singleton_iff.mp h.1,
      (Set.mem_singleton_iff.mp h.1).symm, rfl])
  have hleft : Function.LeftInverse (gluingInl φ) fwd := fun u ↦ Quotient.inductionOn u fun
    | .inl _ => rfl
    | .inr b => by
      change gluingInl φ v₁ = gluingInr φ b
      rw [Subsingleton.elim b v₂, gluingInl_induceSingletonIso_eq_gluingInr]
  refine { toFun := fwd, invFun := gluingInl φ, left_inv := hleft, right_inv := fun _ ↦ rfl,
           map_rel_iff' := fun {u w} ↦ ?_ }
  change H₁.Adj (fwd u) (fwd w) ↔ (glue φ).Adj u w
  rw [← glue_adj_inl_inl φ (fwd u) (fwd w), hleft u, hleft w]

/-- Evaluation of `glueSingletonSubsingletonRightIso` on left vertices. -/
@[simp] theorem glueSingletonSubsingletonRightIso_inl {V₁ V₂ : Type*} [Subsingleton V₂]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (v₁ x : V₁) (v₂ : V₂) :
    glueSingletonSubsingletonRightIso H₁ H₂ v₁ v₂
      (gluingInl (induceSingletonIso H₁ H₂ v₁ v₂) x) = x := rfl
/-- Evaluation of `glueSingletonSubsingletonRightIso` on right vertices. -/
@[simp] theorem glueSingletonSubsingletonRightIso_inr {V₁ V₂ : Type*} [Subsingleton V₂]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ y : V₂) :
    glueSingletonSubsingletonRightIso H₁ H₂ v₁ v₂
      (gluingInr (induceSingletonIso H₁ H₂ v₁ v₂) y) = v₁ := rfl

/-- Paste two subgraph copies `c₁ : H₁.Copy G` and `c₂ : H₂.Copy G` agreeing at `c₁ v₁ = c₂ v₂`
and disjoint off `(v₁, v₂)` into a copy of `glue (induceSingletonIso H₁ H₂ v₁ v₂)` in `G`. -/
def glueSingletonCopy {V₁ V₂ W : Type*} {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    {G : SimpleGraph W} {v₁ : V₁} {v₂ : V₂} (c₁ : H₁.Copy G) (c₂ : H₂.Copy G)
    (hv : c₁ v₁ = c₂ v₂) (hdisj : ∀ x y, c₁ x = c₂ y → x = v₁ ∧ y = v₂) :
    (glue (induceSingletonIso H₁ H₂ v₁ v₂)).Copy G := by
  let φ := induceSingletonIso H₁ H₂ v₁ v₂
  refine
    { toHom :=
        { toFun := Quotient.lift (fun | .inl x => c₁ x | .inr y => c₂ y) (by
            rintro (a₁ | b₁) (a₂ | b₂) h
            · exact congrArg c₁ ((gluingSetoid_inl_inl φ a₁ a₂).mp h)
            · obtain ⟨ha, hb, -⟩ := h; rw [Set.mem_singleton_iff] at ha hb
              subst a₁ b₂; exact hv
            · obtain ⟨ha, hb, -⟩ := h; rw [Set.mem_singleton_iff] at ha hb
              subst a₂ b₁; exact hv.symm
            · exact congrArg c₂ ((gluingSetoid_inr_inr φ b₁ b₂).mp h))
          map_rel' := fun {_ _} hadj ↦ by
            rcases hadj with ⟨_, _, rfl, rfl, ha⟩ | ⟨_, _, rfl, rfl, hb⟩
            exacts [c₁.toHom.map_adj ha, c₂.toHom.map_adj hb] }
      injective' := fun u w ↦ Quotient.inductionOn₂ u w fun r s hrs ↦ by
        rcases r with a₁ | b₁ <;> rcases s with a₂ | b₂
        · exact congrArg (gluingInl φ) (c₁.injective hrs)
        · obtain ⟨rfl, rfl⟩ := hdisj a₁ b₂ hrs
          exact gluingInl_induceSingletonIso_eq_gluingInr H₁ H₂ a₁ b₂
        · obtain ⟨rfl, rfl⟩ := hdisj a₂ b₁ hrs.symm
          exact (gluingInl_induceSingletonIso_eq_gluingInr H₁ H₂ a₂ b₁).symm
        · exact congrArg (gluingInr φ) (c₂.injective hrs) }

/-- Evaluation of `glueSingletonCopy` on left vertices. -/
@[simp] theorem glueSingletonCopy_inl {V₁ V₂ W : Type*} {H₁ : SimpleGraph V₁}
    {H₂ : SimpleGraph V₂} {G : SimpleGraph W} {v₁ : V₁} {v₂ : V₂} (c₁ : H₁.Copy G)
    (c₂ : H₂.Copy G) (hv : c₁ v₁ = c₂ v₂) (hdisj : ∀ x y, c₁ x = c₂ y → x = v₁ ∧ y = v₂)
    (x : V₁) :
    glueSingletonCopy c₁ c₂ hv hdisj (gluingInl (induceSingletonIso H₁ H₂ v₁ v₂) x) =
      c₁ x := rfl
/-- Evaluation of `glueSingletonCopy` on right vertices. -/
@[simp] theorem glueSingletonCopy_inr {V₁ V₂ W : Type*} {H₁ : SimpleGraph V₁}
    {H₂ : SimpleGraph V₂} {G : SimpleGraph W} {v₁ : V₁} {v₂ : V₂} (c₁ : H₁.Copy G)
    (c₂ : H₂.Copy G) (hv : c₁ v₁ = c₂ v₂) (hdisj : ∀ x y, c₁ x = c₂ y → x = v₁ ∧ y = v₂)
    (y : V₂) :
    glueSingletonCopy c₁ c₂ hv hdisj (gluingInr (induceSingletonIso H₁ H₂ v₁ v₂) y) =
      c₂ y := rfl

/-- Whenever two subgraphs `H` and `G` of an ambient simple graph `K` satisfy
`H.verts ∩ G.verts = {v}`, their union `(H ⊔ G).coe` is canonically isomorphic to the
single-vertex gluing `glue (induceSingletonIso H.coe G.coe ⟨v, hvH⟩ ⟨v, hvG⟩)`. -/
noncomputable def supSubgraphIsoGlue {W : Type*} {K : SimpleGraph W} (H G : K.Subgraph) {v : W}
    (hvH : v ∈ H.verts) (hvG : v ∈ G.verts) (hinter : H.verts ∩ G.verts = {v}) :
    (H ⊔ G).coe ≃g glue (induceSingletonIso H.coe G.coe ⟨v, hvH⟩ ⟨v, hvG⟩) := by
  classical
  let φ := induceSingletonIso H.coe G.coe ⟨v, hvH⟩ ⟨v, hvG⟩
  have hmem_inter {x : W} (hxH : x ∈ H.verts) (hxG : x ∈ G.verts) : x = v :=
    Set.mem_singleton_iff.mp (hinter ▸ ⟨hxH, hxG⟩)
  have hmem_sup_iff (x : W) : x ∈ (H ⊔ G).verts ↔ x ∈ H.verts ∪ G.verts := by
    rw [Subgraph.verts_sup]
  let bwd : GluingVertex φ → (H ⊔ G).verts := Quotient.lift
    (fun | .inl a => ⟨a.1, (hmem_sup_iff a.1).mpr (Or.inl a.2)⟩
         | .inr b => ⟨b.1, (hmem_sup_iff b.1).mpr (Or.inr b.2)⟩)
    (by
      rintro (a₁ | b₁) (a₂ | b₂) h
      · rw [(gluingSetoid_inl_inl φ a₁ a₂).mp h]
      · obtain ⟨ha, hb, -⟩ := h; rw [Set.mem_singleton_iff] at ha hb
        exact Subtype.ext (by rw [ha, hb])
      · obtain ⟨ha, hb, -⟩ := h; rw [Set.mem_singleton_iff] at ha hb
        exact Subtype.ext (by rw [hb, ha])
      · rw [(gluingSetoid_inr_inr φ b₁ b₂).mp h])
  let fwd : (H ⊔ G).verts → GluingVertex φ := fun w ↦
    if hwH : w.1 ∈ H.verts then gluingInl φ ⟨w.1, hwH⟩
    else gluingInr φ ⟨w.1, ((hmem_sup_iff w.1).mp w.2).resolve_left hwH⟩
  have hleft : Function.LeftInverse bwd fwd := fun w ↦ by
    dsimp only [fwd]; split_ifs <;> exact Subtype.ext rfl
  have hright : Function.RightInverse bwd fwd := fun u ↦ Quotient.inductionOn u fun
    | .inl a => by
      change fwd ⟨a.1, _⟩ = gluingInl φ a; dsimp only [fwd]
      split_ifs with ha; exacts [rfl, (ha a.2).elim]
    | .inr b => by
      change fwd ⟨b.1, _⟩ = gluingInr φ b; dsimp only [fwd]; split_ifs with hbH
      · have hbv : b.1 = v := hmem_inter hbH b.2
        rw [show (⟨b.1, hbH⟩ : H.verts) = ⟨v, hvH⟩ from Subtype.ext hbv,
          show b = ⟨v, hvG⟩ from Subtype.ext hbv]
        exact gluingInl_induceSingletonIso_eq_gluingInr H.coe G.coe ⟨v, hvH⟩ ⟨v, hvG⟩
      · rfl
  have hcross (a : H.verts) (b : G.verts) :
      (glue φ).Adj (gluingInl φ a) (gluingInr φ b) ↔ (H ⊔ G).Adj a.1 b.1 := by
    rw [glue_induceSingletonIso_adj_inl_inr, Subgraph.sup_adj]
    constructor
    · rintro (⟨rfl, hG⟩ | ⟨rfl, hH⟩)
      exacts [Or.inr ((Subgraph.coe_adj G _ _).mp hG), Or.inl ((Subgraph.coe_adj H _ _).mp hH)]
    · rintro (hH | hG)
      · have hbv : b.1 = v := hmem_inter (H.edge_vert hH.symm) b.2
        exact Or.inr ⟨Subtype.ext hbv, (Subgraph.coe_adj H _ _).mpr (hbv ▸ hH)⟩
      · have hav : a.1 = v := hmem_inter a.2 (G.edge_vert hG)
        exact Or.inl ⟨Subtype.ext hav, (Subgraph.coe_adj G _ _).mpr (hav ▸ hG)⟩
  have hrel (u w : GluingVertex φ) : (glue φ).Adj u w ↔ (H ⊔ G).coe.Adj (bwd u) (bwd w) :=
    Quotient.inductionOn₂ u w fun r s ↦ by
      rcases r with a₁ | b₁ <;> rcases s with a₂ | b₂
      · change (glue φ).Adj (gluingInl φ a₁) (gluingInl φ a₂) ↔ (H ⊔ G).Adj a₁.1 a₂.1
        rw [glue_adj_inl_inl, Subgraph.coe_adj, Subgraph.sup_adj]
        exact ⟨Or.inl, fun h ↦ h.elim id fun hG ↦
          (hG.ne ((hmem_inter a₁.2 (G.edge_vert hG)).trans
            (hmem_inter a₂.2 (G.edge_vert hG.symm)).symm)).elim⟩
      · exact hcross a₁ b₂
      · change (glue φ).Adj (gluingInr φ b₁) (gluingInl φ a₂) ↔ (H ⊔ G).Adj b₁.1 a₂.1
        rw [adj_comm, (H ⊔ G).adj_comm]; exact hcross a₂ b₁
      · change (glue φ).Adj (gluingInr φ b₁) (gluingInr φ b₂) ↔ (H ⊔ G).Adj b₁.1 b₂.1
        rw [glue_adj_inr_inr, Subgraph.coe_adj, Subgraph.sup_adj]
        exact ⟨Or.inr, fun h ↦ h.elim (fun hH ↦
          (hH.ne ((hmem_inter (H.edge_vert hH) b₁.2).trans
            (hmem_inter (H.edge_vert hH.symm) b₂.2).symm)).elim) id⟩
  exact { toFun := fwd, invFun := bwd, left_inv := hleft, right_inv := hright,
          map_rel_iff' := fun {x y} ↦ by
            change (glue φ).Adj (fwd x) (fwd y) ↔ (H ⊔ G).coe.Adj x y
            rw [hrel (fwd x) (fwd y), hleft x, hleft y] }

end SingletonGluing

/-! ### 2. Single-Vertex Gluing of $k$-Partite Representations -/

section PartiteGluing

/-- Disjoint union embedding of `A : Finset (Fin n₁)` and `B : Finset (Fin n₂)` inside
`Fin (n₁ + n₂)` via `Fin.castAddEmb n₂` and `Fin.natAddEmb n₁`. -/
def glueTopSet {n₁ n₂ : ℕ} (A : Finset (Fin n₁)) (B : Finset (Fin n₂)) :
    Finset (Fin (n₁ + n₂)) :=
  A.map (Fin.castAddEmb n₂) ∪ B.map (Fin.natAddEmb n₁)

private lemma disjoint_map_castAddEmb_map_natAddEmb {n₁ n₂ : ℕ} (A : Finset (Fin n₁))
    (B : Finset (Fin n₂)) :
    Disjoint (A.map (Fin.castAddEmb n₂)) (B.map (Fin.natAddEmb n₁)) := by
  refine Finset.disjoint_left.mpr fun z hzA hzB ↦ ?_
  obtain ⟨i, _, rfl⟩ := mem_map.mp hzA; obtain ⟨j, _, hj⟩ := mem_map.mp hzB
  have hval : (Fin.natAdd n₁ j).1 = (Fin.castAdd n₂ i).1 := by
    simpa only [Fin.castAddEmb_apply, Fin.natAddEmb_apply] using congrArg Fin.val hj
  simp only [Fin.val_natAdd, Fin.val_castAdd] at hval; omega

private lemma mem_glueTopSet_castAdd {n₁ n₂ : ℕ} {A : Finset (Fin n₁)} {B : Finset (Fin n₂)}
    (i : Fin n₁) : Fin.castAdd n₂ i ∈ glueTopSet A B ↔ i ∈ A := by
  simp only [glueTopSet, mem_union, mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
  refine ⟨?_, fun hi ↦ Or.inl ⟨i, hi, rfl⟩⟩
  rintro (⟨i', hi', h⟩ | ⟨j, _, h⟩)
  · exact (Fin.castAddEmb n₂).injective h ▸ hi'
  · have hval := congrArg Fin.val h; simp only [Fin.val_natAdd, Fin.val_castAdd] at hval; omega

private lemma mem_glueTopSet_natAdd {n₁ n₂ : ℕ} {A : Finset (Fin n₁)} {B : Finset (Fin n₂)}
    (j : Fin n₂) : Fin.natAdd n₁ j ∈ glueTopSet A B ↔ j ∈ B := by
  simp only [glueTopSet, mem_union, mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
  refine ⟨?_, fun hj ↦ Or.inr ⟨j, hj, rfl⟩⟩
  rintro (⟨i, _, h⟩ | ⟨j', hj', h⟩)
  · have hval := congrArg Fin.val h; simp only [Fin.val_natAdd, Fin.val_castAdd] at hval; omega
  · exact (Fin.natAddEmb n₁).injective h ▸ hj'

private lemma glueTopSet_eq_iff {n₁ n₂ : ℕ} {A₁ A₂ : Finset (Fin n₁)}
    {B₁ B₂ : Finset (Fin n₂)} :
    glueTopSet A₁ B₁ = glueTopSet A₂ B₂ ↔ A₁ = A₂ ∧ B₁ = B₂ := by
  refine ⟨fun h ↦ ⟨ext fun i ↦ ?_, ext fun j ↦ ?_⟩, fun ⟨hA, hB⟩ ↦ hA ▸ hB ▸ rfl⟩
  · rw [← mem_glueTopSet_castAdd (B := B₁), h, mem_glueTopSet_castAdd]
  · rw [← mem_glueTopSet_natAdd (A := A₁), h, mem_glueTopSet_natAdd]

private lemma card_glueTopSet {n₁ n₂ : ℕ} (A : Finset (Fin n₁)) (B : Finset (Fin n₂)) :
    #(glueTopSet A B) = #A + #B := by
  rw [glueTopSet, card_union_of_disjoint (disjoint_map_castAddEmb_map_natAddEmb A B),
    card_map, card_map]

private lemma adj_glueTopSet_left {n₁ n₂ : ℕ} {A₁ A₂ : Finset (Fin n₁)} (B : Finset (Fin n₂))
    (h : (setHypercubeGraph n₁).Adj A₁ A₂) :
    (setHypercubeGraph (n₁ + n₂)).Adj (glueTopSet A₁ B) (glueTopSet A₂ B) := by
  rw [setHypercubeGraph_adj, card_glueTopSet, card_glueTopSet]
  rcases setHypercubeGraph_adj.mp h with ⟨hsub, hc⟩ | ⟨hsub, hc⟩
  · exact Or.inl ⟨Finset.union_subset_union (map_subset_map.mpr hsub) Subset.rfl, by omega⟩
  · exact Or.inr ⟨Finset.union_subset_union (map_subset_map.mpr hsub) Subset.rfl, by omega⟩

private lemma adj_glueTopSet_right {n₁ n₂ : ℕ} (A : Finset (Fin n₁)) {B₁ B₂ : Finset (Fin n₂)}
    (h : (setHypercubeGraph n₂).Adj B₁ B₂) :
    (setHypercubeGraph (n₁ + n₂)).Adj (glueTopSet A B₁) (glueTopSet A B₂) := by
  rw [setHypercubeGraph_adj, card_glueTopSet, card_glueTopSet]
  rcases setHypercubeGraph_adj.mp h with ⟨hsub, hc⟩ | ⟨hsub, hc⟩
  · exact Or.inl ⟨Finset.union_subset_union Subset.rfl (map_subset_map.mpr hsub), by omega⟩
  · exact Or.inr ⟨Finset.union_subset_union Subset.rfl (map_subset_map.mpr hsub), by omega⟩

/-- Combined `(2 * k)`-part assignment on `Fin (n₁ + n₂)` placing `part₁` in `{0, ..., k - 1}`
and `part₂` in `{k, ..., 2 * k - 1}`. -/
def glueTopPart {k n₁ n₂ : ℕ} (part₁ : Fin n₁ → Fin k) (part₂ : Fin n₂ → Fin k) :
    Fin (n₁ + n₂) → Fin (2 * k) :=
  Fin.addCases (fun i ↦ ⟨(part₁ i).1, by omega⟩) (fun j ↦ ⟨k + (part₂ j).1, by omega⟩)

private lemma injOn_glueTopPart {k n₁ n₂ : ℕ} {part₁ : Fin n₁ → Fin k} {part₂ : Fin n₂ → Fin k}
    {A : Finset (Fin n₁)} {B : Finset (Fin n₂)}
    (hA : Set.InjOn part₁ (A : Set (Fin n₁))) (hB : Set.InjOn part₂ (B : Set (Fin n₂))) :
    Set.InjOn (glueTopPart part₁ part₂) (glueTopSet A B : Set (Fin (n₁ + n₂))) := by
  have hcast (i : Fin n₁) : glueTopPart part₁ part₂ (Fin.castAdd n₂ i) =
      ⟨(part₁ i).1, by omega⟩ := Fin.addCases_left i
  have hnat (j : Fin n₂) : glueTopPart part₁ part₂ (Fin.natAdd n₁ j) =
      ⟨k + (part₂ j).1, by omega⟩ := Fin.addCases_right j
  intro x hx y hy hxy; rw [Finset.mem_coe] at hx hy
  simp only [glueTopSet, mem_union, mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply] at hx hy
  rcases hx with ⟨i₁, hi₁, rfl⟩ | ⟨j₁, hj₁, rfl⟩ <;>
    rcases hy with ⟨i₂, hi₂, rfl⟩ | ⟨j₂, hj₂, rfl⟩
  · rw [hcast, hcast, Fin.ext_iff] at hxy
    exact congrArg (Fin.castAdd n₂) (hA hi₁ hi₂ (Fin.ext hxy))
  · rw [hcast, hnat, Fin.ext_iff] at hxy; dsimp only at hxy; omega
  · rw [hnat, hcast, Fin.ext_iff] at hxy; dsimp only at hxy; omega
  · rw [hnat, hnat, Fin.ext_iff] at hxy; dsimp only at hxy
    exact congrArg (Fin.natAdd n₁) (hB hj₁ hj₂ (Fin.ext (by omega)))

/-- Vertex map for top-top single-vertex gluing of two `k`-partite representations. -/
def glueTopVertexMap {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    {v₁ : V₁} {v₂ : V₂} {k n₁ n₂ : ℕ} (rep₁ : PartiteRep H₁ k n₁) (rep₂ : PartiteRep H₂ k n₂) :
    GluingVertex (induceSingletonIso H₁ H₂ v₁ v₂) → Finset (Fin (n₁ + n₂)) :=
  let φ := induceSingletonIso H₁ H₂ v₁ v₂
  Quotient.lift
    (fun | .inl x => glueTopSet (rep₁.toCopy x) (rep₂.toCopy v₂)
         | .inr y => glueTopSet (rep₁.toCopy v₁) (rep₂.toCopy y))
    (by
      rintro (a₁ | b₁) (a₂ | b₂) h
      · rw [(gluingSetoid_inl_inl φ a₁ a₂).mp h]
      · obtain ⟨ha, hb, -⟩ := h; rw [Set.mem_singleton_iff] at ha hb; subst a₁ b₂; rfl
      · obtain ⟨ha, hb, -⟩ := h; rw [Set.mem_singleton_iff] at ha hb; subst a₂ b₁; rfl
      · rw [(gluingSetoid_inr_inr φ b₁ b₂).mp h])

/-- **Top-top single-vertex gluing of $k$-partite representations**: gluing `rep₁` and `rep₂`
along top vertices `v₁` and `v₂` yields a `(2 * k)`-partite representation in `Q_{n₁ + n₂}` in
which the shared vertex remains a top vertex. -/
def partiteRepGlueTop {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    {v₁ : V₁} {v₂ : V₂} {k n₁ n₂ : ℕ} (rep₁ : PartiteRep H₁ k n₁) (rep₂ : PartiteRep H₂ k n₂)
    (hv₁ : rep₁.IsTop v₁) (hv₂ : rep₂.IsTop v₂) :
    PartiteRep (glue (induceSingletonIso H₁ H₂ v₁ v₂)) (2 * k) (n₁ + n₂) :=
  let φ := induceSingletonIso H₁ H₂ v₁ v₂
  have hk : 1 ≤ k := rep₁.hk; have hkn₁ : k ≤ n₁ := rep₁.hkn; have hkn₂ : k ≤ n₂ := rep₂.hkn
  PartiteRep.mkOfSetHypercube (by omega) (by omega)
    (glueTopVertexMap (v₁ := v₁) (v₂ := v₂) rep₁ rep₂)
    (fun u w ↦ Quotient.inductionOn₂ u w fun r s hrs ↦ by
      rcases r with a₁ | b₁ <;> rcases s with a₂ | b₂
      · exact congrArg (gluingInl φ) (rep₁.injective (glueTopSet_eq_iff.mp hrs).1)
      · obtain ⟨ha, hb⟩ := glueTopSet_eq_iff.mp hrs
        rw [rep₁.injective ha, ← rep₂.injective hb]
        exact gluingInl_induceSingletonIso_eq_gluingInr H₁ H₂ v₁ v₂
      · obtain ⟨ha, hb⟩ := glueTopSet_eq_iff.mp hrs
        rw [← rep₁.injective ha, rep₂.injective hb]
        exact (gluingInl_induceSingletonIso_eq_gluingInr H₁ H₂ v₁ v₂).symm
      · exact congrArg (gluingInr φ) (rep₂.injective (glueTopSet_eq_iff.mp hrs).2))
    (fun w ↦ Quotient.inductionOn w fun
      | .inl x => by
        change #(glueTopSet (rep₁.toCopy x) (rep₂.toCopy v₂)) = 2 * k ∨
          #(glueTopSet (rep₁.toCopy x) (rep₂.toCopy v₂)) = 2 * k - 1
        rw [card_glueTopSet, PartiteRep.isTop_iff.mp hv₂]
        rcases rep₁.mem_layers x with hx | hx <;> omega
      | .inr y => by
        change #(glueTopSet (rep₁.toCopy v₁) (rep₂.toCopy y)) = 2 * k ∨
          #(glueTopSet (rep₁.toCopy v₁) (rep₂.toCopy y)) = 2 * k - 1
        rw [card_glueTopSet, PartiteRep.isTop_iff.mp hv₁]
        rcases rep₂.mem_layers y with hy | hy <;> omega)
    (fun {_ _} hadj ↦ by
      rcases hadj with ⟨_, _, rfl, rfl, ha⟩ | ⟨_, _, rfl, rfl, hb⟩
      exacts [adj_glueTopSet_left _ (rep₁.map_adj_setHypercubeGraph ha),
        adj_glueTopSet_right _ (rep₂.map_adj_setHypercubeGraph hb)])
    (glueTopPart rep₁.part rep₂.part)
    (fun w ↦ Quotient.inductionOn w fun
      | .inl x => fun hcard ↦ by
        change #(glueTopSet (rep₁.toCopy x) (rep₂.toCopy v₂)) = 2 * k at hcard
        rw [card_glueTopSet, PartiteRep.isTop_iff.mp hv₂] at hcard
        exact injOn_glueTopPart (rep₁.injOn_part x (by omega)) (rep₂.injOn_part v₂ hv₂)
      | .inr y => fun hcard ↦ by
        change #(glueTopSet (rep₁.toCopy v₁) (rep₂.toCopy y)) = 2 * k at hcard
        rw [card_glueTopSet, PartiteRep.isTop_iff.mp hv₁] at hcard
        exact injOn_glueTopPart (rep₁.injOn_part v₁ hv₁) (rep₂.injOn_part y (by omega)))

/-- The shared vertex `gluingInl _ v₁` remains a top vertex in `partiteRepGlueTop`. -/
theorem partiteRepGlueTop_isTop_shared {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁}
    {H₂ : SimpleGraph V₂} {v₁ : V₁} {v₂ : V₂} {k n₁ n₂ : ℕ} (rep₁ : PartiteRep H₁ k n₁)
    (rep₂ : PartiteRep H₂ k n₂) (hv₁ : rep₁.IsTop v₁) (hv₂ : rep₂.IsTop v₂) :
    (partiteRepGlueTop rep₁ rep₂ hv₁ hv₂).IsTop
      (gluingInl (induceSingletonIso H₁ H₂ v₁ v₂) v₁) := by
  rw [PartiteRep.isTop_iff]
  change #(glueTopSet (rep₁.toCopy v₁) (rep₂.toCopy v₂)) = 2 * k
  rw [card_glueTopSet, PartiteRep.isTop_iff.mp hv₁, PartiteRep.isTop_iff.mp hv₂]; omega

/-- Gluing two `k`-partite representations along top vertices yields a `(2 * k)`-partite
representation of the glued graph. -/
theorem hasKPartiteRep_glue_of_isTop {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁}
    {H₂ : SimpleGraph V₂} {v₁ : V₁} {v₂ : V₂} {k n₁ n₂ : ℕ} (rep₁ : PartiteRep H₁ k n₁)
    (rep₂ : PartiteRep H₂ k n₂) (hv₁ : rep₁.IsTop v₁) (hv₂ : rep₂.IsTop v₂) :
    (glue (induceSingletonIso H₁ H₂ v₁ v₂)).HasKPartiteRep (2 * k) :=
  ⟨n₁ + n₂, ⟨partiteRepGlueTop rep₁ rep₂ hv₁ hv₂⟩⟩

private lemma exists_adj_of_connected_nontrivial {V : Type*} {H : SimpleGraph V}
    (hconn : H.Connected) [Nontrivial V] (v : V) : ∃ z : V, H.Adj v z := by
  obtain ⟨w, hw⟩ := exists_ne v; obtain ⟨p⟩ := hconn.preconnected v w
  cases p with
  | nil => exact (hw.symm rfl).elim
  | cons hadj _ => exact ⟨_, hadj⟩

private lemma exists_image_eq_univ_erase {k n : ℕ} (hk : 1 ≤ k) {A : Finset (Fin n)}
    {part : Fin n → Fin k} (hcard : #A = k - 1) (hinj : Set.InjOn part (A : Set (Fin n))) :
    ∃ r₀ : Fin k, A.image part = univ.erase r₀ := by
  have hsdiff : #(univ \ A.image part) = 1 := by
    rw [card_sdiff_of_subset (subset_univ _), card_fin, card_image_of_injOn hinj, hcard]; omega
  obtain ⟨r₀, hr₀⟩ := card_eq_one.mp hsdiff
  refine ⟨r₀, ext fun r ↦ ?_⟩
  have hmem : r ∈ univ \ A.image part ↔ r = r₀ := by rw [hr₀, mem_singleton]
  rw [mem_sdiff] at hmem; rw [mem_erase]
  exact ⟨fun hr ↦ ⟨fun h ↦ (hmem.mpr h).2 hr, mem_univ r⟩,
    fun ⟨hne, _⟩ ↦ Classical.byContradiction fun hnr ↦ hne (hmem.mp ⟨mem_univ r, hnr⟩)⟩

private lemma map_embedding_adj_setHypercubeGraph {n m : ℕ} (ε : Fin n ↪ Fin m)
    {A₁ A₂ : Finset (Fin n)} (h : (setHypercubeGraph n).Adj A₁ A₂) :
    (setHypercubeGraph m).Adj (A₁.map ε) (A₂.map ε) := by
  rw [setHypercubeGraph_adj, card_map, card_map]
  rcases setHypercubeGraph_adj.mp h with ⟨hsub, hc⟩ | ⟨hsub, hc⟩
  exacts [Or.inl ⟨map_subset_map.mpr hsub, hc⟩, Or.inr ⟨map_subset_map.mpr hsub, hc⟩]

/-- **Bottom-bottom single-vertex gluing of $k$-partite representations**: gluing connected
graphs `H₁` and `H₂` with `k`-partite representations `rep₁` and `rep₂` along bottom vertices
`v₁` and `v₂` yields a `k`-partite representation of the glued graph in which the shared vertex
remains a bottom vertex. -/
theorem exists_partiteRep_glue_of_isBot {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁}
    {H₂ : SimpleGraph V₂} {v₁ : V₁} {v₂ : V₂} {k n₁ n₂ : ℕ}
    (h₁ : H₁.Connected) (h₂ : H₂.Connected)
    (rep₁ : PartiteRep H₁ k n₁) (rep₂ : PartiteRep H₂ k n₂)
    (hv₁ : rep₁.IsBot v₁) (hv₂ : rep₂.IsBot v₂) :
    ∃ n : ℕ, ∃ rep : PartiteRep (glue (induceSingletonIso H₁ H₂ v₁ v₂)) k n,
      rep.IsBot (gluingInl (induceSingletonIso H₁ H₂ v₁ v₂) v₁) := by
  classical
  let φ := induceSingletonIso H₁ H₂ v₁ v₂
  by_cases hnt₁ : Nontrivial V₁
  · by_cases hnt₂ : Nontrivial V₂
    · obtain ⟨z₁, hz₁⟩ := exists_adj_of_connected_nontrivial h₁ v₁
      obtain ⟨z₂, hz₂⟩ := exists_adj_of_connected_nontrivial h₂ v₂
      let u := rep₁.toCopy v₁; let w := rep₂.toCopy v₂
      have hinj_u : Set.InjOn rep₁.part (u : Set (Fin n₁)) :=
        (rep₁.injOn_part z₁ (rep₁.isTop_of_adj_isBot hz₁ hv₁)).mono
          (rep₁.subset_of_adj_isBot hz₁ hv₁)
      have hinj_w : Set.InjOn rep₂.part (w : Set (Fin n₂)) :=
        (rep₂.injOn_part z₂ (rep₂.isTop_of_adj_isBot hz₂ hv₂)).mono
          (rep₂.subset_of_adj_isBot hz₂ hv₂)
      obtain ⟨r₁, hr₁⟩ :=
        exists_image_eq_univ_erase rep₁.hk (PartiteRep.isBot_iff.mp hv₁) hinj_u
      obtain ⟨r₂, hr₂⟩ :=
        exists_image_eq_univ_erase rep₁.hk (PartiteRep.isBot_iff.mp hv₂) hinj_w
      let σ : Equiv.Perm (Fin k) := Equiv.swap r₂ r₁
      let part₂' : Fin n₂ → Fin k := fun j ↦ σ (rep₂.part j)
      have hinj_w' : Set.InjOn part₂' (w : Set (Fin n₂)) := σ.injective.comp_injOn hinj_w
      have himg_eq : w.image part₂' = u.image rep₁.part := by
        rw [hr₁]; ext r; simp only [mem_image, mem_erase, mem_univ, and_true, part₂']
        refine ⟨fun ⟨j, hj, hjr⟩ h ↦ (mem_erase.mp (hr₂ ▸ mem_image_of_mem rep₂.part hj)).1
          (σ.injective (hjr.trans (h.trans (Equiv.swap_apply_left r₂ r₁).symm))), fun hr ↦ ?_⟩
        have hsr : σ.symm r ∈ w.image rep₂.part := by
          rw [hr₂, mem_erase]
          exact ⟨fun h ↦ hr ((σ.apply_symm_apply r).symm.trans
            ((congrArg σ h).trans (Equiv.swap_apply_left r₂ r₁))), mem_univ _⟩
        obtain ⟨j, hj, hjr⟩ := mem_image.mp hsr
        exact ⟨j, hj, by rw [hjr, σ.apply_symm_apply]⟩
      let S : Set (Fin k) := (u.image rep₁.part : Set (Fin k))
      have hbij_u : Set.BijOn rep₁.part (u : Set (Fin n₁)) S :=
        ⟨by dsimp only [S]; rw [coe_image]; exact Set.mapsTo_image _ _, hinj_u,
          by dsimp only [S]; rw [coe_image]; exact Set.surjOn_image _ _⟩
      have hbij_w : Set.BijOn part₂' (w : Set (Fin n₂)) S :=
        ⟨by dsimp only [S]; rw [← himg_eq, coe_image]; exact Set.mapsTo_image _ _, hinj_w',
          by dsimp only [S]; rw [← himg_eq, coe_image]; exact Set.surjOn_image _ _⟩
      let eu := Set.BijOn.equiv rep₁.part hbij_u
      let ew := Set.BijOn.equiv part₂' hbij_w
      let τ := eu.trans ew.symm
      have hτ_part (b : {j : Fin n₂ // j ∈ (w : Set (Fin n₂))}) :
          rep₁.part (τ.symm b).1 = part₂' b.1 :=
        congrArg Subtype.val (eu.apply_symm_apply (ew b))
      let M := Fin n₁ ⊕ {j : Fin n₂ // j ∉ w}
      let m := Fintype.card M
      let eM : M ≃ Fin m := Fintype.equivFin M
      have hkm : k ≤ m := le_trans rep₁.hkn <| by
        have hle := Fintype.card_le_of_injective (Sum.inl : Fin n₁ → M) Sum.inl_injective
        rwa [Fintype.card_fin] at hle
      let ι₁ : Fin n₁ ↪ M := Function.Embedding.inl
      let ι₂_fun : Fin n₂ → M := fun j ↦
        if hj : j ∈ w then .inl (τ.symm ⟨j, hj⟩).1 else .inr ⟨j, hj⟩
      let ι₂ : Fin n₂ ↪ M :=
        { toFun := ι₂_fun
          inj' := fun j₁ j₂ h ↦ by
            by_cases hj₁ : j₁ ∈ w <;> by_cases hj₂ : j₂ ∈ w <;>
              simp only [ι₂_fun, hj₁, hj₂, ↓reduceDIte] at h
            · exact congrArg Subtype.val (τ.symm.injective (Subtype.ext (Sum.inl.inj h)))
            · nomatch h
            · nomatch h
            · exact congrArg Subtype.val (Sum.inr.inj h) }
      have huw_map : u.map ι₁ = w.map ι₂ := by
        ext z; simp only [mem_map]; constructor
        · rintro ⟨i, hi, rfl⟩; let b := τ ⟨i, hi⟩; have hb : b.1 ∈ w := b.2
          refine ⟨b.1, hb, ?_⟩; change ι₂_fun b.1 = Sum.inl i
          simp only [ι₂_fun, hb, ↓reduceDIte]
          exact congrArg Sum.inl (congrArg Subtype.val (τ.symm_apply_apply ⟨i, hi⟩))
        · rintro ⟨j, hj, rfl⟩; change ∃ i ∈ u, Sum.inl i = ι₂_fun j
          simp only [ι₂_fun, hj, ↓reduceDIte]
          exact ⟨(τ.symm ⟨j, hj⟩).1, (τ.symm ⟨j, hj⟩).2, rfl⟩
      let ε₁ : Fin n₁ ↪ Fin m := ι₁.trans eM.toEmbedding
      let ε₂ : Fin n₂ ↪ Fin m := ι₂.trans eM.toEmbedding
      have huw_ε : u.map ε₁ = w.map ε₂ := by rw [← Finset.map_map, ← Finset.map_map, huw_map]
      let f : GluingVertex φ → Finset (Fin m) := Quotient.lift
        (fun | .inl x => (rep₁.toCopy x).map ε₁ | .inr y => (rep₂.toCopy y).map ε₂)
        (by
          rintro (a₁ | b₁) (a₂ | b₂) h
          · rw [(gluingSetoid_inl_inl φ a₁ a₂).mp h]
          · obtain ⟨ha, hb, -⟩ := h; rw [Set.mem_singleton_iff] at ha hb
            subst a₁ b₂; exact huw_ε
          · obtain ⟨ha, hb, -⟩ := h; rw [Set.mem_singleton_iff] at ha hb
            subst a₂ b₁; exact huw_ε.symm
          · rw [(gluingSetoid_inr_inr φ b₁ b₂).mp h])
      let partM : M → Fin k := fun | .inl i => rep₁.part i | .inr j => part₂' j.1
      let part : Fin m → Fin k := fun z ↦ partM (eM.symm z)
      have hpart_ε₁ (i : Fin n₁) : part (ε₁ i) = rep₁.part i := by
        simp only [part, ε₁, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
          Equiv.symm_apply_apply]; rfl
      have hpart_ε₂ (j : Fin n₂) : part (ε₂ j) = part₂' j := by
        simp only [part, ε₂, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
          Equiv.symm_apply_apply]
        change partM (ι₂_fun j) = part₂' j
        by_cases hj : j ∈ w <;> simp only [ι₂_fun, hj, ↓reduceDIte]
        exacts [hτ_part ⟨j, hj⟩, rfl]
      have hsub_w_of_map_eq {a : V₁} {b : V₂}
          (hrs : (rep₁.toCopy a).map ε₁ = (rep₂.toCopy b).map ε₂) : a = v₁ ∧ b = v₂ := by
        have hmap : (rep₁.toCopy a).map ι₁ = (rep₂.toCopy b).map ι₂ :=
          (Finset.map_inj (f := eM.toEmbedding)).mp
            (by simpa only [ε₁, ε₂, Finset.map_map] using hrs)
        have hsub : rep₂.toCopy b ⊆ w := fun j hj ↦ by
          obtain ⟨i, _, hi⟩ := mem_map.mp (hmap ▸ mem_map_of_mem ι₂ hj)
          change Sum.inl i = ι₂_fun j at hi
          by_cases hjw : j ∈ w
          · exact hjw
          · simp only [ι₂_fun, hjw, ↓reduceDIte] at hi; nomatch hi
        have hcard_le : #w ≤ #(rep₂.toCopy b) := by
          rw [PartiteRep.isBot_iff.mp hv₂]; rcases rep₂.mem_layers b with hb | hb <;> omega
        have hb_eq : b = v₂ := rep₂.injective (eq_of_subset_of_card_le hsub hcard_le)
        subst b
        exact ⟨rep₁.injective (Finset.map_inj.mp (hmap.trans huw_map.symm)), rfl⟩
      let rep_bot : PartiteRep (glue φ) k m :=
        PartiteRep.mkOfSetHypercube rep₁.hk hkm f
          (fun z₁' z₂' ↦ Quotient.inductionOn₂ z₁' z₂' fun r s hrs ↦ by
            rcases r with a₁ | b₁ <;> rcases s with a₂ | b₂
            · exact congrArg (gluingInl φ) (rep₁.injective (Finset.map_inj.mp hrs))
            · obtain ⟨rfl, rfl⟩ := hsub_w_of_map_eq hrs
              exact gluingInl_induceSingletonIso_eq_gluingInr H₁ H₂ a₁ b₂
            · obtain ⟨rfl, rfl⟩ := hsub_w_of_map_eq hrs.symm
              exact (gluingInl_induceSingletonIso_eq_gluingInr H₁ H₂ a₂ b₁).symm
            · exact congrArg (gluingInr φ) (rep₂.injective (Finset.map_inj.mp hrs)))
          (fun z ↦ Quotient.inductionOn z fun
            | .inl x => by
              change #((rep₁.toCopy x).map ε₁) = k ∨ #((rep₁.toCopy x).map ε₁) = k - 1
              rw [card_map]; exact rep₁.mem_layers x
            | .inr y => by
              change #((rep₂.toCopy y).map ε₂) = k ∨ #((rep₂.toCopy y).map ε₂) = k - 1
              rw [card_map]; exact rep₂.mem_layers y)
          (fun {_ _} hadj ↦ by
            rcases hadj with ⟨_, _, rfl, rfl, ha⟩ | ⟨_, _, rfl, rfl, hb⟩
            · exact map_embedding_adj_setHypercubeGraph ε₁ (rep₁.map_adj_setHypercubeGraph ha)
            · exact map_embedding_adj_setHypercubeGraph ε₂ (rep₂.map_adj_setHypercubeGraph hb))
          part
          (fun z ↦ Quotient.inductionOn z fun
            | .inl x => fun hcard a ha b hb hab ↦ by
              change #((rep₁.toCopy x).map ε₁) = k at hcard; rw [card_map] at hcard
              obtain ⟨i₁, hi₁, rfl⟩ := mem_map.mp ha; obtain ⟨i₂, hi₂, rfl⟩ := mem_map.mp hb
              rw [hpart_ε₁, hpart_ε₁] at hab
              exact congrArg ε₁ (rep₁.injOn_part x hcard hi₁ hi₂ hab)
            | .inr y => fun hcard a ha b hb hab ↦ by
              change #((rep₂.toCopy y).map ε₂) = k at hcard; rw [card_map] at hcard
              obtain ⟨j₁, hj₁, rfl⟩ := mem_map.mp ha; obtain ⟨j₂, hj₂, rfl⟩ := mem_map.mp hb
              rw [hpart_ε₂, hpart_ε₂] at hab
              exact congrArg ε₂ (rep₂.injOn_part y hcard hj₁ hj₂ (σ.injective hab)))
      refine ⟨m, rep_bot, ?_⟩
      rw [PartiteRep.isBot_iff]; change #((rep₁.toCopy v₁).map ε₁) = k - 1
      rw [card_map, PartiteRep.isBot_iff.mp hv₁]
    · have : Subsingleton V₂ := not_nontrivial_iff_subsingleton.mp hnt₂
      exact ⟨n₁, rep₁.compIso (glueSingletonSubsingletonRightIso H₁ H₂ v₁ v₂), hv₁⟩
  · have : Subsingleton V₁ := not_nontrivial_iff_subsingleton.mp hnt₁
    exact ⟨n₂, rep₂.compIso (glueSingletonSubsingletonLeftIso H₁ H₂ v₁ v₂), hv₂⟩

/-- Gluing connected graphs `H₁` and `H₂` with `k`-partite representations along bottom vertices
preserves `HasKPartiteRep k`. -/
theorem hasKPartiteRep_glue_of_isBot {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁}
    {H₂ : SimpleGraph V₂} {v₁ : V₁} {v₂ : V₂} {k n₁ n₂ : ℕ}
    (h₁ : H₁.Connected) (h₂ : H₂.Connected)
    (rep₁ : PartiteRep H₁ k n₁) (rep₂ : PartiteRep H₂ k n₂)
    (hv₁ : rep₁.IsBot v₁) (hv₂ : rep₂.IsBot v₂) :
    (glue (induceSingletonIso H₁ H₂ v₁ v₂)).HasKPartiteRep k :=
  let ⟨n, rep, _⟩ := exists_partiteRep_glue_of_isBot h₁ h₂ rep₁ rep₂ hv₁ hv₂; ⟨n, ⟨rep⟩⟩

/-- **Single-vertex gluing of partite representations (gluing form)**: if connected graphs `H₁`
and `H₂` carry `k`-partite representations in which `v₁` and `v₂` are either both top vertices
or both bottom vertices, then their single-vertex gluing admits a partite representation. -/
theorem hasPartiteRep_glue_of_same_layer {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁}
    {H₂ : SimpleGraph V₂} {v₁ : V₁} {v₂ : V₂} {k n₁ n₂ : ℕ}
    (h₁ : H₁.Connected) (h₂ : H₂.Connected)
    (rep₁ : PartiteRep H₁ k n₁) (rep₂ : PartiteRep H₂ k n₂)
    (hlayer : (rep₁.IsTop v₁ ∧ rep₂.IsTop v₂) ∨ (rep₁.IsBot v₁ ∧ rep₂.IsBot v₂)) :
    (glue (induceSingletonIso H₁ H₂ v₁ v₂)).HasPartiteRep :=
  hlayer.elim (fun ⟨ht₁, ht₂⟩ ↦ (hasKPartiteRep_glue_of_isTop rep₁ rep₂ ht₁ ht₂).hasPartiteRep)
    (fun ⟨hb₁, hb₂⟩ ↦ (hasKPartiteRep_glue_of_isBot h₁ h₂ rep₁ rep₂ hb₁ hb₂).hasPartiteRep)

/-- **Single-vertex gluing of partite representations (ambient subgraph union form)**: if
connected subgraphs `H` and `G` of an ambient graph `K` satisfy `H.verts ∩ G.verts = {v}` and
carry `k`-partite representations in which `v` is either a top vertex for both or a bottom
vertex for both, then `(H ⊔ G).coe` admits a partite representation. -/
theorem hasPartiteRep_sup_subgraph {W : Type*} {K : SimpleGraph W} {H G : K.Subgraph}
    {v : W} {k n₁ n₂ : ℕ} (hH : H.coe.Connected) (hG : G.coe.Connected)
    (repH : PartiteRep H.coe k n₁) (repG : PartiteRep G.coe k n₂)
    (hinter : H.verts ∩ G.verts = {v})
    (hlayer :
      (repH.IsTop ⟨v, ((Set.ext_iff.mp hinter v).mpr rfl).1⟩ ∧
        repG.IsTop ⟨v, ((Set.ext_iff.mp hinter v).mpr rfl).2⟩) ∨
      (repH.IsBot ⟨v, ((Set.ext_iff.mp hinter v).mpr rfl).1⟩ ∧
        repG.IsBot ⟨v, ((Set.ext_iff.mp hinter v).mpr rfl).2⟩)) :
    (H ⊔ G).coe.HasPartiteRep :=
  (supSubgraphIsoGlue H G ((Set.ext_iff.mp hinter v).mpr rfl).1
    ((Set.ext_iff.mp hinter v).mpr rfl).2 hinter).hasPartiteRep_iff.mpr
    (hasPartiteRep_glue_of_same_layer hH hG repH repG hlayer)

end PartiteGluing

/-! ### 3. $q$-Fold Bouquets $F = F_1 \cup \dots \cup F_q$ -/

section Bouquet

/-- Vertex type of the `q`-fold bouquet of `(H, v₀)`: a central vertex `.inl ()` representing
the shared root `v₀`, together with `q` disjoint copies of `{x : V // x ≠ v₀}`. -/
abbrev BouquetVertex (V : Type*) (_v₀ : V) (q : ℕ) : Type _ :=
  Unit ⊕ (Fin q × {x : V // x ≠ _v₀})

/-- The central shared vertex of `BouquetVertex V v₀ q` corresponding to `v₀`. -/
def bouquetCenter {V : Type*} (v₀ : V) (q : ℕ) : BouquetVertex V v₀ q := .inl ()
/-- Definitional expansion of `bouquetCenter`. -/
theorem bouquetCenter_def {V : Type*} (v₀ : V) (q : ℕ) : bouquetCenter v₀ q = .inl () := rfl

/-- Map sending `x : V` into the `i`-th petal of `BouquetVertex V v₀ q`, sending `v₀` to
`bouquetCenter v₀ q` and `x ≠ v₀` to `.inr (i, ⟨x, hx⟩)`. -/
noncomputable def bouquetPetal {V : Type*} (v₀ : V) (q : ℕ) (i : Fin q) (x : V) :
    BouquetVertex V v₀ q := by
  classical exact if hx : x = v₀ then .inl () else .inr (i, ⟨x, hx⟩)

/-- Every petal map sends `v₀` to `bouquetCenter v₀ q`. -/
@[simp] theorem bouquetPetal_self {V : Type*} (v₀ : V) (q : ℕ) (i : Fin q) :
    bouquetPetal v₀ q i v₀ = bouquetCenter v₀ q := by simp [bouquetPetal, bouquetCenter]
/-- Explicit value of `bouquetPetal` away from `v₀`. -/
theorem bouquetPetal_of_ne {V : Type*} {v₀ : V} (q : ℕ) (i : Fin q) {x : V} (hx : x ≠ v₀) :
    bouquetPetal v₀ q i x = .inr (i, ⟨x, hx⟩) := by simp [bouquetPetal, hx]

/-- Each petal map `bouquetPetal v₀ q i` is injective. -/
theorem bouquetPetal_injective {V : Type*} (v₀ : V) (q : ℕ) (i : Fin q) :
    Function.Injective (bouquetPetal v₀ q i) := by
  intro x y h; by_cases hx : x = v₀ <;> by_cases hy : y = v₀
  · exact hx.trans hy.symm
  · subst x
    rw [bouquetPetal_self, bouquetPetal_of_ne q i hy, bouquetCenter_def] at h; nomatch h
  · subst y
    rw [bouquetPetal_of_ne q i hx, bouquetPetal_self, bouquetCenter_def] at h; nomatch h
  · rw [bouquetPetal_of_ne q i hx, bouquetPetal_of_ne q i hy] at h
    exact congrArg Subtype.val (Prod.mk.inj (Sum.inr.inj h)).2

/-- `bouquetPetal v₀ q i x` equals `bouquetCenter v₀ q` iff `x = v₀`. -/
@[simp] theorem bouquetPetal_eq_center_iff {V : Type*} {v₀ : V} {q : ℕ} {i : Fin q} {x : V} :
    bouquetPetal v₀ q i x = bouquetCenter v₀ q ↔ x = v₀ :=
  ⟨fun h ↦ bouquetPetal_injective v₀ q i (h.trans (bouquetPetal_self v₀ q i).symm),
    fun h ↦ h ▸ bouquetPetal_self v₀ q i⟩

/-- Equality characterization between petal images across arbitrary petals `i, j : Fin q`. -/
theorem bouquetPetal_eq_bouquetPetal_iff {V : Type*} {v₀ : V} {q : ℕ} {i j : Fin q} {x y : V} :
    bouquetPetal v₀ q i x = bouquetPetal v₀ q j y ↔ (x = v₀ ∧ y = v₀) ∨ (i = j ∧ x = y) := by
  by_cases hx : x = v₀
  · subst x; rw [bouquetPetal_self, eq_comm, bouquetPetal_eq_center_iff]
    exact ⟨fun hy ↦ Or.inl ⟨rfl, hy⟩, fun h ↦ h.elim And.right fun ⟨_, h⟩ ↦ h.symm⟩
  · by_cases hy : y = v₀
    · subst y; rw [bouquetPetal_self, bouquetPetal_eq_center_iff]; simp [hx]
    · rw [bouquetPetal_of_ne q i hx, bouquetPetal_of_ne q j hy]; simp [hx, hy, Subtype.ext_iff]

/-- Canonical projection folding all `q` petals of `BouquetVertex V v₀ q` onto `V`. -/
def bouquetProj {V : Type*} (v₀ : V) (q : ℕ) : BouquetVertex V v₀ q → V
  | .inl () => v₀
  | .inr (_, x) => x.1

/-- `bouquetProj` sends `bouquetCenter v₀ q` to `v₀`. -/
@[simp] theorem bouquetProj_center {V : Type*} (v₀ : V) (q : ℕ) :
    bouquetProj v₀ q (bouquetCenter v₀ q) = v₀ := rfl
/-- `bouquetProj` sends a non-center petal vertex `.inr (i, x)` to `x.1`. -/
@[simp] theorem bouquetProj_inr {V : Type*} (v₀ : V) (q : ℕ) (i : Fin q)
    (x : {x : V // x ≠ v₀}) : bouquetProj v₀ q (.inr (i, x)) = x.1 := rfl
/-- `bouquetProj` is a left inverse to every petal map `bouquetPetal v₀ q i`. -/
@[simp] theorem bouquetProj_petal {V : Type*} (v₀ : V) (q : ℕ) (i : Fin q) (x : V) :
    bouquetProj v₀ q (bouquetPetal v₀ q i x) = x := by
  by_cases hx : x = v₀
  · subst x; rw [bouquetPetal_self, bouquetProj_center]
  · rw [bouquetPetal_of_ne q i hx]; rfl

/-- The `q`-fold bouquet $F = F_1 \cup \dots \cup F_q$ of `(H, v₀)`: union of `q` copies of `H`
pairwise sharing only the central vertex corresponding to `v₀`. -/
def bouquetGraph {V : Type*} (H : SimpleGraph V) (v₀ : V) (q : ℕ) :
    SimpleGraph (BouquetVertex V v₀ q) where
  Adj u w := ∃ (i : Fin q) (x y : V),
    bouquetPetal v₀ q i x = u ∧ bouquetPetal v₀ q i y = w ∧ H.Adj x y
  symm := ⟨fun _ _ ⟨i, x, y, hu, hw, hadj⟩ ↦ ⟨i, y, x, hw, hu, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨i, _, _, hu, hw, hadj⟩ ↦
    hadj.ne (bouquetPetal_injective v₀ q i (hu.trans hw.symm))⟩

/-- Adjacency characterization in `bouquetGraph H v₀ q`. -/
theorem bouquetGraph_adj_def {V : Type*} {H : SimpleGraph V} {v₀ : V} {q : ℕ}
    {u w : BouquetVertex V v₀ q} :
    (bouquetGraph H v₀ q).Adj u w ↔ ∃ (i : Fin q) (x y : V),
      bouquetPetal v₀ q i x = u ∧ bouquetPetal v₀ q i y = w ∧ H.Adj x y := Iff.rfl

/-- `bouquetProj` as a graph homomorphism `bouquetGraph H v₀ q →g H`. -/
def bouquetProjHom {V : Type*} (H : SimpleGraph V) (v₀ : V) (q : ℕ) :
    bouquetGraph H v₀ q →g H where
  toFun := bouquetProj v₀ q
  map_rel' := by rintro _ _ ⟨i, x, y, rfl, rfl, hadj⟩; simpa only [bouquetProj_petal] using hadj

/-- Evaluation of `bouquetProjHom`. -/
@[simp] theorem bouquetProjHom_apply {V : Type*} (H : SimpleGraph V) (v₀ : V) (q : ℕ)
    (u : BouquetVertex V v₀ q) : bouquetProjHom H v₀ q u = bouquetProj v₀ q u := rfl

/-- Within a single petal `i : Fin q`, adjacency in `bouquetGraph H v₀ q` matches `H.Adj`. -/
@[simp] theorem bouquetGraph_adj_petal_petal {V : Type*} {H : SimpleGraph V} {v₀ : V} {q : ℕ}
    (i : Fin q) (x y : V) :
    (bouquetGraph H v₀ q).Adj (bouquetPetal v₀ q i x) (bouquetPetal v₀ q i y) ↔ H.Adj x y :=
  ⟨fun hadj ↦ by
      simpa only [bouquetProjHom_apply, bouquetProj_petal] using
        (bouquetProjHom H v₀ q).map_adj hadj,
    fun hadj ↦ ⟨i, x, y, rfl, rfl, hadj⟩⟩

/-- Induced subgraph embedding of the `i`-th petal $F_i \cong H$ into `bouquetGraph H v₀ q`. -/
noncomputable def bouquetPetalEmb {V : Type*} (H : SimpleGraph V) (v₀ : V) (q : ℕ) (i : Fin q) :
    H ↪g bouquetGraph H v₀ q where
  toFun := bouquetPetal v₀ q i
  inj' := bouquetPetal_injective v₀ q i
  map_rel_iff' := bouquetGraph_adj_petal_petal i _ _

/-- Evaluation of `bouquetPetalEmb`. -/
@[simp] theorem bouquetPetalEmb_apply {V : Type*} (H : SimpleGraph V) (v₀ : V) (q : ℕ)
    (i : Fin q) (x : V) : bouquetPetalEmb H v₀ q i x = bouquetPetal v₀ q i x := rfl

/-- Distinct petals of `bouquetGraph H v₀ q` intersect purely at `bouquetCenter v₀ q`. -/
theorem range_bouquetPetalEmb_inter {V : Type*} (H : SimpleGraph V) (v₀ : V) (q : ℕ)
    {i j : Fin q} (hij : i ≠ j) :
    Set.range (bouquetPetalEmb H v₀ q i) ∩ Set.range (bouquetPetalEmb H v₀ q j) =
      {bouquetCenter v₀ q} := by
  ext u
  simp only [Set.mem_inter_iff, Set.mem_range, bouquetPetalEmb_apply, Set.mem_singleton_iff]
  refine ⟨?_, fun h ↦ h ▸ ⟨⟨v₀, bouquetPetal_self v₀ q i⟩, ⟨v₀, bouquetPetal_self v₀ q j⟩⟩⟩
  rintro ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
  rcases bouquetPetal_eq_bouquetPetal_iff.mp hy.symm with ⟨rfl, _⟩ | ⟨hEq, _⟩
  exacts [bouquetPetal_self x q i, (hij hEq).elim]

/-- **Pigeonhole petal selection**: for any subgraph copy `f : (bouquetGraph H v₀ q).Copy G` and
any finite vertex subset `B` with `#B < q`, there is a petal `i : Fin q` whose non-center
vertices all map outside `B`. -/
theorem exists_petal_disjoint_finset_of_card_lt {V α : Type*} {H : SimpleGraph V}
    {G : SimpleGraph α} {v₀ : V} {q : ℕ} (f : (bouquetGraph H v₀ q).Copy G)
    (B : Finset α) (hB : #B < q) :
    ∃ i : Fin q, ∀ x : V, x ≠ v₀ → f (bouquetPetalEmb H v₀ q i x) ∉ B := by
  classical
  by_contra! hall; choose x hx hmem using hall
  let g : Fin q → B := fun i ↦ ⟨f (bouquetPetalEmb H v₀ q i (x i)), hmem i⟩
  have hginj : Function.Injective g := fun i j hij ↦ by
    rcases bouquetPetal_eq_bouquetPetal_iff.mp (f.injective (congrArg Subtype.val hij)) with
      ⟨h0, _⟩ | ⟨heq, _⟩
    exacts [(hx i h0).elim, heq]
  have hle := Fintype.card_le_of_injective g hginj
  rw [Fintype.card_fin, Fintype.card_coe] at hle; omega

/-- If `H` is connected, then `bouquetGraph H v₀ q` is connected for every `q : ℕ`. -/
theorem connected_bouquetGraph {V : Type*} {H : SimpleGraph V} (v₀ : V) (q : ℕ)
    (hconn : H.Connected) : (bouquetGraph H v₀ q).Connected := by
  rw [connected_iff_exists_forall_reachable]; refine ⟨bouquetCenter v₀ q, fun u ↦ ?_⟩
  rcases u with ⟨⟩ | ⟨i, ⟨x, hx⟩⟩
  · exact Reachable.rfl
  · have hreach := (hconn.preconnected v₀ x).map (bouquetPetalEmb H v₀ q i).toHom
    have h0 : (bouquetPetalEmb H v₀ q i).toHom v₀ = bouquetCenter v₀ q :=
      bouquetPetal_self v₀ q i
    have hx' : (bouquetPetalEmb H v₀ q i).toHom x = .inr (i, ⟨x, hx⟩) :=
      bouquetPetal_of_ne q i hx
    rwa [h0, hx'] at hreach

/-- Lifting a bipartition `(odd, even)` of `H` along `bouquetProj` yields a bipartition of
`bouquetGraph H v₀ q`. -/
theorem isBipartiteWith_bouquetGraph {V : Type*} {H : SimpleGraph V} (v₀ : V) (q : ℕ)
    {odd even : Set V} (hbip : H.IsBipartiteWith odd even) :
    (bouquetGraph H v₀ q).IsBipartiteWith (bouquetProj v₀ q ⁻¹' odd)
      (bouquetProj v₀ q ⁻¹' even) where
  disjoint := hbip.disjoint.preimage (bouquetProj v₀ q)
  mem_of_adj _ _ hadj := hbip.mem_of_adj ((bouquetProjHom H v₀ q).map_adj hadj)

/-- Preimages along `bouquetProj` preserve covering bipartitions `odd ∪ even = Set.univ`. -/
theorem bouquetProj_preimage_union_eq_univ {V : Type*} (v₀ : V) (q : ℕ) {odd even : Set V}
    (hcov : odd ∪ even = Set.univ) :
    (bouquetProj v₀ q ⁻¹' odd) ∪ (bouquetProj v₀ q ⁻¹' even) = Set.univ := by
  rw [← Set.preimage_union, hcov, Set.preimage_univ]

/-- If `H` is bipartite, then `bouquetGraph H v₀ q` is bipartite for every `q : ℕ`. -/
theorem isBipartite_bouquetGraph {V : Type*} {H : SimpleGraph V} (v₀ : V) (q : ℕ)
    (hbip : H.IsBipartite) : (bouquetGraph H v₀ q).IsBipartite :=
  let ⟨c⟩ := hbip; ⟨c.comp (bouquetProjHom H v₀ q)⟩

/-- Inductive isomorphism identifying the `(q + 1)`-fold bouquet with the single-vertex gluing
of the `q`-fold bouquet and one additional copy of `H` along `bouquetCenter` and `v₀`. -/
noncomputable def bouquetGraphSuccIsoGlue {V : Type*} (H : SimpleGraph V) (v₀ : V) (q : ℕ) :
    bouquetGraph H v₀ (q + 1) ≃g
      glue (induceSingletonIso (bouquetGraph H v₀ q) H (bouquetCenter v₀ q) v₀) := by
  let φ := induceSingletonIso (bouquetGraph H v₀ q) H (bouquetCenter v₀ q) v₀
  let fwd : BouquetVertex V v₀ (q + 1) → GluingVertex φ
    | .inl () => gluingInl φ (bouquetCenter v₀ q)
    | .inr (i, x) => Fin.lastCases (gluingInr φ x.1) (fun j ↦ gluingInl φ (.inr (j, x))) i
  let bwd : GluingVertex φ → BouquetVertex V v₀ (q + 1) := Quotient.lift
    (fun | .inl (.inl ()) => .inl ()
         | .inl (.inr (j, x)) => .inr (Fin.castSucc j, x)
         | .inr y => bouquetPetal v₀ (q + 1) (Fin.last q) y)
    (by
      rintro ((⟨⟩ | ⟨j₁, x₁⟩) | y₁) ((⟨⟩ | ⟨j₂, x₂⟩) | y₂) h
      · rfl
      · cases (gluingSetoid_inl_inl φ _ _).mp h
      · obtain ⟨_, hy, -⟩ := h; rw [Set.mem_singleton_iff] at hy; subst y₂
        exact (bouquetPetal_self v₀ (q + 1) (Fin.last q)).symm
      · cases (gluingSetoid_inl_inl φ _ _).mp h
      · rw [(gluingSetoid_inl_inl φ _ _).mp h]
      · cases Set.mem_singleton_iff.mp h.1
      · obtain ⟨_, hy, -⟩ := h; rw [Set.mem_singleton_iff] at hy; subst y₁
        exact bouquetPetal_self v₀ (q + 1) (Fin.last q)
      · cases Set.mem_singleton_iff.mp h.1
      · rw [(gluingSetoid_inr_inr φ y₁ y₂).mp h])
  have hleft : Function.LeftInverse bwd fwd := fun
    | .inl () => rfl
    | .inr (i, x) => Fin.lastCases
        (by change bwd (Fin.lastCases _ _ (Fin.last q)) = _; rw [Fin.lastCases_last]
            exact bouquetPetal_of_ne (q + 1) (Fin.last q) x.2)
        (fun j ↦ by change bwd (Fin.lastCases _ _ (Fin.castSucc j)) = _
                    rw [Fin.lastCases_castSucc]; rfl) i
  have hright : Function.RightInverse bwd fwd := fun z ↦ Quotient.inductionOn z fun
    | .inl (.inl ()) => rfl
    | .inl (.inr (j, x)) => by
      change fwd (.inr (Fin.castSucc j, x)) = gluingInl φ (.inr (j, x))
      dsimp only [fwd]; rw [Fin.lastCases_castSucc]
    | .inr y => by
      change fwd (bouquetPetal v₀ (q + 1) (Fin.last q) y) = gluingInr φ y
      by_cases hy : y = v₀
      · subst y; rw [bouquetPetal_self]
        exact gluingInl_induceSingletonIso_eq_gluingInr (bouquetGraph H v₀ q) H
          (bouquetCenter v₀ q) v₀
      · rw [bouquetPetal_of_ne (q + 1) (Fin.last q) hy]
        dsimp only [fwd]; rw [Fin.lastCases_last]
  have hbwd_inl_petal (j : Fin q) (x : V) :
      bwd (gluingInl φ (bouquetPetal v₀ q j x)) =
        bouquetPetal v₀ (q + 1) (Fin.castSucc j) x := by
    by_cases hx : x = v₀
    · subst x; rw [bouquetPetal_self, bouquetPetal_self]; rfl
    · rw [bouquetPetal_of_ne q j hx, bouquetPetal_of_ne (q + 1) (Fin.castSucc j) hx]; rfl
  have hbwd_inr (x : V) : bwd (gluingInr φ x) = bouquetPetal v₀ (q + 1) (Fin.last q) x := rfl
  have hrel (z₁ z₂ : GluingVertex φ) :
      (glue φ).Adj z₁ z₂ ↔ (bouquetGraph H v₀ (q + 1)).Adj (bwd z₁) (bwd z₂) := by
    refine ⟨?_, fun ⟨i, x, y, h₁, h₂, hadj⟩ ↦ ?_⟩
    · rintro (⟨_, _, rfl, rfl, ⟨j, x, y, rfl, rfl, hadj⟩⟩ | ⟨x, y, rfl, rfl, hadj⟩)
      · rw [hbwd_inl_petal, hbwd_inl_petal, bouquetGraph_adj_petal_petal]; exact hadj
      · rw [hbwd_inr, hbwd_inr, bouquetGraph_adj_petal_petal]; exact hadj
    · revert h₁ h₂; refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · intro h₁ h₂; rw [← hbwd_inr x] at h₁; rw [← hbwd_inr y] at h₂
        rw [← hright.injective h₁, ← hright.injective h₂, glue_adj_inr_inr]; exact hadj
      · intro h₁ h₂; rw [← hbwd_inl_petal j x] at h₁; rw [← hbwd_inl_petal j y] at h₂
        rw [← hright.injective h₁, ← hright.injective h₂, glue_adj_inl_inl,
          bouquetGraph_adj_petal_petal]; exact hadj
  exact { toFun := fwd, invFun := bwd, left_inv := hleft, right_inv := hright,
          map_rel_iff' := fun {u w} ↦ by
            change (glue φ).Adj (fwd u) (fwd w) ↔ (bouquetGraph H v₀ (q + 1)).Adj u w
            rw [hrel (fwd u) (fwd w), hleft u, hleft w] }

/-- `bouquetGraphSuccIsoGlue` maps `bouquetCenter v₀ (q + 1)` to
`gluingInl _ (bouquetCenter v₀ q)`. -/
@[simp] theorem bouquetGraphSuccIsoGlue_center {V : Type*} (H : SimpleGraph V)
    (v₀ : V) (q : ℕ) :
    bouquetGraphSuccIsoGlue H v₀ q (bouquetCenter v₀ (q + 1)) =
      gluingInl (induceSingletonIso (bouquetGraph H v₀ q) H (bouquetCenter v₀ q) v₀)
        (bouquetCenter v₀ q) := rfl

private def bouquetZeroCopy {V : Type*} (H : SimpleGraph V) (v₀ : V) :
    (bouquetGraph H v₀ 0).Copy H where
  toHom := bouquetProjHom H v₀ 0
  injective' := fun u w _ ↦ by
    rcases u with ⟨⟩ | ⟨i, _⟩ <;> rcases w with ⟨⟩ | ⟨j, _⟩
    exacts [rfl, Fin.elim0 j, Fin.elim0 i, Fin.elim0 i]

/-- **Partite representation of $q$-fold bouquets**: if `H` is connected and admits a partite
representation, then `bouquetGraph H v₀ q` admits a partite representation for every `q : ℕ`. -/
theorem hasPartiteRep_bouquetGraph {V : Type*} {H : SimpleGraph V} (v₀ : V) (q : ℕ)
    (hconn : H.Connected) (hrep : H.HasPartiteRep) :
    (bouquetGraph H v₀ q).HasPartiteRep := by
  obtain ⟨k, n, ⟨rep⟩⟩ := hrep
  rcases rep.isTop_or_isBot v₀ with hv₀ | hv₀
  · suffices h : ∃ k_q n_q : ℕ, k ≤ k_q ∧ ∃ rep_q :
        PartiteRep (bouquetGraph H v₀ q) k_q n_q, rep_q.IsTop (bouquetCenter v₀ q) from
      let ⟨k_q, n_q, _, rep_q, _⟩ := h; ⟨k_q, n_q, ⟨rep_q⟩⟩
    induction q with
    | zero => exact ⟨k, n, le_rfl, rep.compCopy (bouquetZeroCopy H v₀), hv₀⟩
    | succ q ih =>
      obtain ⟨k_q, n_q, hle, rep_q, htop_q⟩ := ih
      have htop' : (rep.liftTo hle).IsTop v₀ := (rep.liftTo_isTop_iff hle v₀).mpr hv₀
      let rep_glue := partiteRepGlueTop rep_q (rep.liftTo hle) htop_q htop'
      have hk_pos : 1 ≤ k := rep.hk
      refine ⟨2 * k_q, _, by omega, rep_glue.compIso (bouquetGraphSuccIsoGlue H v₀ q), ?_⟩
      simpa only [PartiteRep.compIso_isTop_iff, bouquetGraphSuccIsoGlue_center] using
        partiteRepGlueTop_isTop_shared rep_q (rep.liftTo hle) htop_q htop'
  · suffices h : ∃ n_q : ℕ,
        ∃ rep_q : PartiteRep (bouquetGraph H v₀ q) k n_q, rep_q.IsBot (bouquetCenter v₀ q) from
      let ⟨n_q, rep_q, _⟩ := h; ⟨k, n_q, ⟨rep_q⟩⟩
    induction q with
    | zero => exact ⟨n, rep.compCopy (bouquetZeroCopy H v₀), hv₀⟩
    | succ q ih =>
      obtain ⟨n_q, rep_q, hbot_q⟩ := ih
      obtain ⟨n', rep_glue, hbot_glue⟩ := exists_partiteRep_glue_of_isBot
        (connected_bouquetGraph v₀ q hconn) hconn rep_q rep hbot_q hv₀
      refine ⟨n', rep_glue.compIso (bouquetGraphSuccIsoGlue H v₀ q), ?_⟩
      simpa only [PartiteRep.compIso_isBot_iff, bouquetGraphSuccIsoGlue_center] using hbot_glue

end Bouquet

end Papers.arxiv_2308_11366
