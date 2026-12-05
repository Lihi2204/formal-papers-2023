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

public import PaperLib.Combinatorics.SimpleGraph.Gluing
public import Papers.arxiv_2308_11366.ThetaGraph

/-!
# Axenovich's Graph Family $H(q)$, Block Structure, and Partite-Representation Obstruction

This module formalizes the glued theta-graph family $H(q)$ constructed in Maria Axenovich, *"A
class of graphs of zero Turán density in a hypercube"* (`arXiv:2308.11366v1`):

1. **Axenovich's graph $H(q)$**: `axenovichGraph` gluing a subdivision vertex of $\Theta_1$ to a
   main pole of $\Theta_2$, symmetry invariance `axenovichGraphIsoAny` across any choice of
   subdivision vertex and main pole, induced hypercube embedding `axenovichHypercubeEmb`,
   cubicality `isCubical_axenovichGraph`, nice edge-coloring `axenovichNiceEdgeColoring`,
   connectedness, cut-vertex witness, block classification `isBlock_axenovichGraph_iff` (`2 ≤ q`),
   and block partite representations `hasPartiteRep_induce_of_isBlock_axenovichGraph`.
2. **Hypercube-layer pole distance and partite obstruction**: proof of the hypercube-layer
   main-pole Hamming-distance identity (`#(a ∆ a') = 2` for $q \ge 3$), the forced top-pole
   triangle extension `{u₁, u₃} ∪ A`, `{u₂, u₃} ∪ A`, `{u₁, u₂} ∪ A`,
   `not_exists_partColoring_axenovichGraph_layer`, and `not_hasPartiteRep_axenovichGraph` (`3 ≤ q`).

## Main declarations

- `Papers.arxiv_2308_11366.axenovichGraph`, `Papers.arxiv_2308_11366.axenovichSharedVertex`,
  `Papers.arxiv_2308_11366.axenovichGraphIsoAny`,
  `Papers.arxiv_2308_11366.axenovichHypercubeEmb`,
  `Papers.arxiv_2308_11366.isCubical_axenovichGraph`,
  `Papers.arxiv_2308_11366.axenovichNiceEdgeColoring`,
  `Papers.arxiv_2308_11366.isNiceEdgeColoring_axenovichNiceEdgeColoring`,
  `Papers.arxiv_2308_11366.isBlock_axenovichGraph_iff`,
  `Papers.arxiv_2308_11366.iso_thetaGraph_of_isBlock_axenovichGraph`,
  `Papers.arxiv_2308_11366.hasPartiteRep_induce_of_isBlock_axenovichGraph`.
- `Papers.arxiv_2308_11366.thetaGraph_layer_mainPole_symmDiff`,
  `Papers.arxiv_2308_11366.thetaGraph_layer_exists_triangle_extension`,
  `Papers.arxiv_2308_11366.not_exists_partColoring_thetaGraph_layer_of_top_mainPole`,
  `Papers.arxiv_2308_11366.not_exists_partColoring_axenovichGraph_layer`,
  `Papers.arxiv_2308_11366.not_hasPartiteRep_axenovichGraph`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2308.11366v1`):
- Section 1 ($H(q)$ definition and Figure 1 ): `axenovichGraph`,
  `axenovichGraphIsoAny`, `axenovichNiceEdgeColoring`.
- Section 2, Proof of  (cubicality of $H(q)$, non-existence of partite
  representations for $q \ge 3$, and partite representations of blocks of $H(q)$):
  `isCubical_axenovichGraph`, `thetaGraph_layer_mainPole_symmDiff`,
  `thetaGraph_layer_exists_triangle_extension`, `not_hasPartiteRep_axenovichGraph`,
  `hasPartiteRep_induce_of_isBlock_axenovichGraph`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset SimpleGraph
open scoped symmDiff

namespace Papers.arxiv_2308_11366

section AxenovichGraph

/-- Graph isomorphism between singleton induced subgraphs of arbitrary simple graphs. -/
def induceSingletonIso {V₁ V₂ : Type*} (A : SimpleGraph V₁) (B : SimpleGraph V₂)
    (u₀ : V₁) (v₀ : V₂) : A.induce {u₀} ≃g B.induce {v₀} where
  toFun _ := ⟨v₀, Set.mem_singleton v₀⟩
  invFun _ := ⟨u₀, Set.mem_singleton u₀⟩
  left_inv x := Subtype.ext (Set.mem_singleton_iff.mp x.2).symm
  right_inv y := Subtype.ext (Set.mem_singleton_iff.mp y.2).symm
  map_rel_iff' {x₁ x₂} := by
    have hx : x₁ = x₂ := Subtype.ext
      ((Set.mem_singleton_iff.mp x₁.2).trans (Set.mem_singleton_iff.mp x₂.2).symm)
    subst hx; simp

/-- Isomorphisms `α : A₁ ≃g A₂` and `β : B₁ ≃g B₂` sending `u₁ ↦ u₂` and `v₁ ↦ v₂` induce an
isomorphism between the singleton gluings. -/
def glueSingletonCongr {V₁ V₂ W₁ W₂ : Type*} {A₁ : SimpleGraph V₁} {A₂ : SimpleGraph V₂}
    {B₁ : SimpleGraph W₁} {B₂ : SimpleGraph W₂} {u₁ : V₁} {u₂ : V₂} {v₁ : W₁} {v₂ : W₂}
    (α : A₁ ≃g A₂) (β : B₁ ≃g B₂) (hu : α u₁ = u₂) (hv : β v₁ = v₂) :
    glue (induceSingletonIso A₁ B₁ u₁ v₁) ≃g glue (induceSingletonIso A₂ B₂ u₂ v₂) := by
  let φ₁ := induceSingletonIso A₁ B₁ u₁ v₁
  let φ₂ := induceSingletonIso A₂ B₂ u₂ v₂
  let fwd : GluingVertex φ₁ → GluingVertex φ₂ :=
    Quotient.lift (fun | .inl a => gluingInl φ₂ (α a) | .inr b => gluingInr φ₂ (β b)) (by
      rintro (a₁ | b₁) (a₂ | b₂) h
      · simp only [gluingSetoid_inl_inl] at h; rw [h]
      · obtain ⟨ha, hb, -⟩ := h; rw [Set.mem_singleton_iff] at ha hb
        change gluingInl φ₂ (α a₁) = gluingInr φ₂ (β b₂)
        rw [ha, hb, hu, hv]; exact (gluingInl_eq_gluingInr_iff φ₂).mpr ⟨rfl, rfl, Subtype.ext rfl⟩
      · obtain ⟨ha, hb, -⟩ := h; rw [Set.mem_singleton_iff] at ha hb
        change gluingInr φ₂ (β b₁) = gluingInl φ₂ (α a₂)
        rw [ha, hb, hu, hv]; exact (gluingInr_eq_gluingInl_iff φ₂).mpr ⟨rfl, rfl, Subtype.ext rfl⟩
      · simp only [gluingSetoid_inr_inr] at h; rw [h])
  let bwd : GluingVertex φ₂ → GluingVertex φ₁ :=
    Quotient.lift (fun | .inl a => gluingInl φ₁ (α.symm a) | .inr b => gluingInr φ₁ (β.symm b)) (by
      rintro (a₁ | b₁) (a₂ | b₂) h
      · simp only [gluingSetoid_inl_inl] at h; rw [h]
      · obtain ⟨ha, hb, -⟩ := h; rw [Set.mem_singleton_iff] at ha hb
        change gluingInl φ₁ (α.symm a₁) = gluingInr φ₁ (β.symm b₂)
        rw [ha, hb, ← hu, ← hv, α.symm_apply_apply, β.symm_apply_apply]
        exact (gluingInl_eq_gluingInr_iff φ₁).mpr ⟨rfl, rfl, Subtype.ext rfl⟩
      · obtain ⟨ha, hb, -⟩ := h; rw [Set.mem_singleton_iff] at ha hb
        change gluingInr φ₁ (β.symm b₁) = gluingInl φ₁ (α.symm a₂)
        rw [ha, hb, ← hu, ← hv, α.symm_apply_apply, β.symm_apply_apply]
        exact (gluingInr_eq_gluingInl_iff φ₁).mpr ⟨rfl, rfl, Subtype.ext rfl⟩
      · simp only [gluingSetoid_inr_inr] at h; rw [h])
  have hleft : Function.LeftInverse bwd fwd := fun u ↦ Quotient.inductionOn u fun
    | .inl a => by change gluingInl φ₁ (α.symm (α a)) = gluingInl φ₁ a; simp
    | .inr b => by change gluingInr φ₁ (β.symm (β b)) = gluingInr φ₁ b; simp
  have hright : Function.RightInverse bwd fwd := fun u ↦ Quotient.inductionOn u fun
    | .inl a => by change gluingInl φ₂ (α (α.symm a)) = gluingInl φ₂ a; simp
    | .inr b => by change gluingInr φ₂ (β (β.symm b)) = gluingInr φ₂ b; simp
  refine { toFun := fwd, invFun := bwd, left_inv := hleft, right_inv := hright,
           map_rel_iff' := fun {u v} ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩ }
  · change (glue φ₂).Adj (fwd u) (fwd v) at h
    have hback : (glue φ₁).Adj (bwd (fwd u)) (bwd (fwd v)) := by
      rcases h with ⟨a₁, a₂, h₁, h₂, hadj⟩ | ⟨b₁, b₂, h₁, h₂, hadj⟩
      · rw [← h₁, ← h₂]; exact (glue_adj_inl_inl φ₁ _ _).mpr (α.symm.map_adj_iff.mpr hadj)
      · rw [← h₁, ← h₂]; exact (glue_adj_inr_inr φ₁ _ _).mpr (β.symm.map_adj_iff.mpr hadj)
    rwa [hleft u, hleft v] at hback
  · rcases h with ⟨a₁, a₂, rfl, rfl, hadj⟩ | ⟨b₁, b₂, rfl, rfl, hadj⟩
    · exact (glue_adj_inl_inl φ₂ _ _).mpr (α.map_adj_iff.mpr hadj)
    · exact (glue_adj_inr_inr φ₂ _ _).mpr (β.map_adj_iff.mpr hadj)

/-- Induced graph embedding of a singleton gluing into `G □ H`. -/
def glueSingletonBoxProdEmb {V₁ V₂ U₁ U₂ : Type*} {A : SimpleGraph V₁} {B : SimpleGraph V₂}
    {G : SimpleGraph U₁} {H : SimpleGraph U₂} (e₁ : A ↪g G) (e₂ : B ↪g H) (u₀ : V₁) (v₀ : V₂) :
    glue (induceSingletonIso A B u₀ v₀) ↪g G □ H := by
  let φ := induceSingletonIso A B u₀ v₀
  have hgl : gluingInl φ u₀ = gluingInr φ v₀ :=
    (gluingInl_eq_gluingInr_iff φ).mpr ⟨rfl, rfl, Subtype.ext rfl⟩
  refine
    { toFun := Quotient.lift (fun | .inl a => (e₁ a, e₂ v₀) | .inr b => (e₁ u₀, e₂ b)) (by
        rintro (a₁ | b₁) (a₂ | b₂) h
        · simp only [gluingSetoid_inl_inl] at h; rw [h]
        · obtain ⟨ha, hb, -⟩ := h; rw [Set.mem_singleton_iff] at ha hb; subst ha; subst hb; rfl
        · obtain ⟨ha, hb, -⟩ := h; rw [Set.mem_singleton_iff] at ha hb; subst ha; subst hb; rfl
        · simp only [gluingSetoid_inr_inr] at h; rw [h])
      inj' := fun x y ↦ Quotient.inductionOn₂ x y fun r s hrs ↦ by
        rcases r with a₁ | b₁ <;> rcases s with a₂ | b₂
        · exact congrArg (gluingInl φ) (e₁.injective (Prod.mk.inj hrs).1)
        · obtain ⟨h1, h2⟩ := Prod.mk.inj hrs; rw [e₁.injective h1, ← e₂.injective h2]; exact hgl
        · obtain ⟨h1, h2⟩ := Prod.mk.inj hrs; rw [← e₁.injective h1, e₂.injective h2]
          exact hgl.symm
        · exact congrArg (gluingInr φ) (e₂.injective (Prod.mk.inj hrs).2)
      map_rel_iff' := fun {x y} ↦ Quotient.inductionOn₂ x y fun r s ↦ by
        have hcross (a : V₁) (b : V₂) : (G □ H).Adj (e₁ a, e₂ v₀) (e₁ u₀, e₂ b) ↔
            (glue φ).Adj (gluingInl φ a) (gluingInr φ b) := by
          rw [boxProd_adj, e₁.map_rel_iff, e₂.map_rel_iff, e₁.injective.eq_iff, e₂.injective.eq_iff]
          by_cases ha : a = u₀
          · subst ha; rw [hgl, glue_adj_inr_inr]; simp
          · by_cases hb : b = v₀
            · subst hb; rw [← hgl, glue_adj_inl_inl]; simp
            · simp [ha, Ne.symm hb, not_glue_adj_inl_inr φ ha hb]
        rcases r with a₁ | b₁ <;> rcases s with a₂ | b₂
        · change (G □ H).Adj (e₁ a₁, e₂ v₀) (e₁ a₂, e₂ v₀) ↔
            (glue φ).Adj (gluingInl φ a₁) (gluingInl φ a₂); simp [boxProd_adj, e₁.map_rel_iff]
        · exact hcross a₁ b₂
        · change (G □ H).Adj (e₁ u₀, e₂ b₁) (e₁ a₂, e₂ v₀) ↔
            (glue φ).Adj (gluingInr φ b₁) (gluingInl φ a₂)
          rw [adj_comm, adj_comm (glue φ)]; exact hcross a₂ b₁
        · change (G □ H).Adj (e₁ u₀, e₂ b₁) (e₁ u₀, e₂ b₂) ↔
            (glue φ).Adj (gluingInr φ b₁) (gluingInr φ b₂); simp [boxProd_adj, e₂.map_rel_iff] }

/-- Singleton induced-subgraph isomorphism identifying `thetaSubdiv q i b₁` with
`thetaMainPole q b₂`. -/
def thetaSubdivMainPoleIso (q : ℕ) (i : Fin q) (b₁ b₂ : Fin 2) :
    (thetaGraph q).induce {thetaSubdiv q i b₁} ≃g (thetaGraph q).induce {thetaMainPole q b₂} :=
  induceSingletonIso (thetaGraph q) (thetaGraph q) (thetaSubdiv q i b₁) (thetaMainPole q b₂)

/-- Canonical gluing isomorphism identifying `thetaSubdiv q ⟨0, hq⟩ 0` with `thetaMainPole q 0`. -/
def axenovichGluingIso (q : ℕ) (hq : 1 ≤ q) :
    (thetaGraph q).induce {thetaSubdiv q ⟨0, hq⟩ 0} ≃g
      (thetaGraph q).induce {thetaMainPole q 0} :=
  thetaSubdivMainPoleIso q ⟨0, hq⟩ 0 0

/-- **Axenovich's graph $H(q)$**: union of two copies $\Theta_1, \Theta_2$ of $\Theta(q)$ sharing a
single vertex that is a subdivision vertex in $\Theta_1$ and a main pole in $\Theta_2$. -/
def axenovichGraph (q : ℕ) (hq : 1 ≤ q) :
    SimpleGraph (GluingVertex (axenovichGluingIso q hq)) :=
  glue (axenovichGluingIso q hq)

theorem axenovichGraph_def (q : ℕ) (hq : 1 ≤ q) :
    axenovichGraph q hq = glue (axenovichGluingIso q hq) := rfl

/-- Gluing two copies of `thetaGraph q` along any subdivision vertex `(i, b₁)` and any main pole
`b₂` produces a graph isomorphic to `axenovichGraph q hq`. -/
def axenovichGraphIsoAny (q : ℕ) (hq : 1 ≤ q) (i : Fin q) (b₁ b₂ : Fin 2) :
    glue (thetaSubdivMainPoleIso q i b₁ b₂) ≃g axenovichGraph q hq :=
  glueSingletonCongr (thetaGraphAut (Equiv.swap i ⟨0, hq⟩) (Equiv.swap b₁ 0))
    (thetaGraphAut (Equiv.refl (Fin q)) (Equiv.swap b₂ 0)) (by simp) (by simp)

/-- Decidable relation instance on `(gluingSetoid (axenovichGluingIso q hq)).r`. -/
instance instDecidableRelAxenovichSetoid (q : ℕ) (hq : 1 ≤ q) :
    DecidableRel (gluingSetoid (axenovichGluingIso q hq)).r
  | .inl a₁, .inl a₂ => inferInstanceAs (Decidable (a₁ = a₂))
  | .inr b₁, .inr b₂ => inferInstanceAs (Decidable (b₁ = b₂))
  | .inl a, .inr b => decidable_of_iff (a = thetaSubdiv q ⟨0, hq⟩ 0 ∧ b = thetaMainPole q 0)
      ⟨fun ⟨ha, hb⟩ ↦ ⟨ha, hb, Subtype.ext hb.symm⟩, fun ⟨ha, hb, _⟩ ↦ ⟨ha, hb⟩⟩
  | .inr b, .inl a => decidable_of_iff (a = thetaSubdiv q ⟨0, hq⟩ 0 ∧ b = thetaMainPole q 0)
      ⟨fun ⟨ha, hb⟩ ↦ ⟨ha, hb, Subtype.ext hb.symm⟩, fun ⟨ha, hb, _⟩ ↦ ⟨ha, hb⟩⟩

/-- Decidable equality on the vertex type of `axenovichGraph q hq`. -/
instance instDecidableEqAxenovichVertex (q : ℕ) (hq : 1 ≤ q) :
    DecidableEq (GluingVertex (axenovichGluingIso q hq)) := Quotient.decidableEq

/-- Finite vertex-type instance for `axenovichGraph q hq`. -/
noncomputable instance instFintypeAxenovichVertex (q : ℕ) (hq : 1 ≤ q) :
    Fintype (GluingVertex (axenovichGluingIso q hq)) :=
  Quotient.fintype (gluingSetoid (axenovichGluingIso q hq))

/-- Decidable adjacency instance for `axenovichGraph q hq`. -/
noncomputable instance instDecidableRelAxenovichGraph (q : ℕ) (hq : 1 ≤ q) :
    DecidableRel (axenovichGraph q hq).Adj := fun u v ↦ by
  rw [axenovichGraph_def, glue_adj_def]; exact inferInstance

/-- Exact vertex count `6 * q + 3` of `axenovichGraph q hq`. -/
theorem card_axenovichVertex (q : ℕ) (hq : 1 ≤ q) :
    Fintype.card (GluingVertex (axenovichGluingIso q hq)) = 6 * q + 3 := by
  have hadd := card_gluingVertex_add (axenovichGluingIso q hq)
  have h1 : Fintype.card ({thetaSubdiv q ⟨0, hq⟩ 0} : Set _) = 1 := Fintype.card_unique
  rw [h1, card_thetaVertex] at hadd; omega

/-- Induced graph embedding of the first copy $\Theta_1$ into `axenovichGraph q hq`. -/
def axenovichInl (q : ℕ) (hq : 1 ≤ q) : thetaGraph q ↪g axenovichGraph q hq :=
  gluingInlEmb (axenovichGluingIso q hq)

/-- Induced graph embedding of the second copy $\Theta_2$ into `axenovichGraph q hq`. -/
def axenovichInr (q : ℕ) (hq : 1 ≤ q) : thetaGraph q ↪g axenovichGraph q hq :=
  gluingInrEmb (axenovichGluingIso q hq)

/-- The unique vertex shared by $\Theta_1$ and $\Theta_2$ in `axenovichGraph q hq`. -/
def axenovichSharedVertex (q : ℕ) (hq : 1 ≤ q) : GluingVertex (axenovichGluingIso q hq) :=
  axenovichInl q hq (thetaSubdiv q ⟨0, hq⟩ 0)

theorem axenovichSharedVertex_def (q : ℕ) (hq : 1 ≤ q) :
    axenovichSharedVertex q hq = axenovichInl q hq (thetaSubdiv q ⟨0, hq⟩ 0) := rfl

/-- Identification of `axenovichSharedVertex q hq` with `thetaMainPole q 0` in $\Theta_2$. -/
theorem axenovichSharedVertex_eq_inr (q : ℕ) (hq : 1 ≤ q) :
    axenovichSharedVertex q hq = axenovichInr q hq (thetaMainPole q 0) :=
  (gluingInl_eq_gluingInr_iff (axenovichGluingIso q hq)).mpr ⟨rfl, rfl, Subtype.ext rfl⟩

/-- In `axenovichGraph q hq`, main pole `0` of $\Theta_1$ is adjacent to main pole `0` of
$\Theta_2$. -/
theorem adj_axenovichGraph_mainPoles (q : ℕ) (hq : 1 ≤ q) :
    (axenovichGraph q hq).Adj (axenovichInl q hq (thetaMainPole q 0))
      (axenovichInr q hq (thetaMainPole q 0)) := by
  rw [← axenovichSharedVertex_eq_inr, axenovichSharedVertex_def]
  exact (axenovichInl q hq).map_rel_iff.mpr (thetaMainPole_adj_thetaSubdiv q ⟨0, hq⟩ 0)

/-- Explicit induced graph embedding of `axenovichGraph q hq` into `hypercubeGraph (2 * q + 4)`. -/
def axenovichHypercubeEmb (q : ℕ) (hq : 1 ≤ q) :
    axenovichGraph q hq ↪g hypercubeGraph (2 * q + 4) :=
  (glueSingletonBoxProdEmb (thetaLayerBoolEmb q) (thetaLayerBoolEmb q)
    (thetaSubdiv q ⟨0, hq⟩ 0) (thetaMainPole q 0)).trans
    ((hypercubeGraphAddIsoBoxProd (q + 2) (q + 2)).symm.trans
      (hammingGraphCongr (finCongr (by omega : (q + 2) + (q + 2) = 2 * q + 4))
        (Equiv.refl Bool))).toRelEmbedding

/-- `axenovichGraph q hq` is bipartite. -/
theorem isBipartite_axenovichGraph (q : ℕ) (hq : 1 ≤ q) :
    (axenovichGraph q hq).IsBipartite := by
  obtain ⟨c⟩ := isBipartite_hypercubeGraph (2 * q + 4)
  exact ⟨c.comp (axenovichHypercubeEmb q hq).toHom⟩

/-- For `1 ≤ q`, `axenovichGraph q hq` is connected. -/
theorem connected_axenovichGraph (q : ℕ) (hq : 1 ≤ q) :
    (axenovichGraph q hq).Connected := by
  have hθ := connected_thetaGraph hq
  rw [connected_iff_exists_forall_reachable]
  refine ⟨axenovichSharedVertex q hq, fun u ↦ ?_⟩
  rcases gluingVertex_eq_inl_or_inr (axenovichGluingIso q hq) u with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · exact (hθ.preconnected (thetaSubdiv q ⟨0, hq⟩ 0) a).map (axenovichInl q hq).toHom
  · rw [axenovichSharedVertex_eq_inr]
    exact (hθ.preconnected (thetaMainPole q 0) b).map (axenovichInr q hq).toHom

private lemma range_axenovichInl_inter_range_axenovichInr (q : ℕ) (hq : 1 ≤ q) :
    Set.range (axenovichInl q hq) ∩ Set.range (axenovichInr q hq) =
      {axenovichSharedVertex q hq} := by
  change Set.range (gluingInl (axenovichGluingIso q hq)) ∩
      Set.range (gluingInr (axenovichGluingIso q hq)) = _
  rw [range_gluingInl_inter_range_gluingInr, Set.image_singleton]; rfl

/-- Every walk in `axenovichGraph q hq` from $\Theta_1$ to $\Theta_2$ passes through
`axenovichSharedVertex q hq`. -/
theorem mem_support_axenovichSharedVertex {q : ℕ} (hq : 1 ≤ q)
    {u w : GluingVertex (axenovichGluingIso q hq)} (hu : u ∈ Set.range (axenovichInl q hq))
    (hw : w ∈ Set.range (axenovichInr q hq)) (p : (axenovichGraph q hq).Walk u w) :
    axenovichSharedVertex q hq ∈ p.support := by
  induction p with
  | @nil x =>
    have hmem : x ∈ Set.range (axenovichInl q hq) ∩ Set.range (axenovichInr q hq) := ⟨hu, hw⟩
    rw [range_axenovichInl_inter_range_axenovichInr, Set.mem_singleton_iff] at hmem
    subst hmem; simp
  | @cons x y z hadj _ ih =>
    by_cases hxs : x = axenovichSharedVertex q hq
    · subst hxs; simp
    · rcases hadj with ⟨a₁, a₂, hx, hy, -⟩ | ⟨b₁, b₂, hx, -, -⟩
      · exact List.mem_cons_of_mem _ (ih ⟨a₂, hy⟩ hw)
      · have hmem : x ∈ Set.range (axenovichInl q hq) ∩ Set.range (axenovichInr q hq) :=
          ⟨hu, ⟨b₁, hx⟩⟩
        rw [range_axenovichInl_inter_range_axenovichInr, Set.mem_singleton_iff] at hmem
        exact False.elim (hxs hmem)

/-- `axenovichSharedVertex q hq` is a cut vertex of `axenovichGraph q hq`. -/
theorem isCutVertex_axenovichSharedVertex (q : ℕ) (hq : 1 ≤ q) :
    (axenovichGraph q hq).IsCutVertex (axenovichSharedVertex q hq) := by
  rw [isCutVertex_iff_exists_forall_walk_mem_support]
  have hus : axenovichInl q hq (thetaMainPole q 0) ≠ axenovichSharedVertex q hq :=
    (axenovichInl q hq).injective.ne (thetaMainPole_ne_thetaSubdiv 0 ⟨0, hq⟩ 0)
  have hws : axenovichInr q hq (thetaMainPole q 1) ≠ axenovichSharedVertex q hq := by
    rw [axenovichSharedVertex_eq_inr]; exact (axenovichInr q hq).injective.ne (by simp)
  exact ⟨_, _, hus, hws, (connected_axenovichGraph q hq).preconnected _ _,
    mem_support_axenovichSharedVertex hq ⟨_, rfl⟩ ⟨_, rfl⟩⟩

private lemma isBlock_range_gluedCopy {q : ℕ} (hq : 2 ≤ q) (hq1 : 1 ≤ q)
    (emb : thetaGraph q ↪g axenovichGraph q hq1)
    (hs : axenovichSharedVertex q hq1 ∈ Set.range emb)
    (u₀ : GluingVertex (axenovichGluingIso q hq1)) (hu₀ : u₀ ∈ Set.range emb)
    (hus : u₀ ≠ axenovichSharedVertex q hq1)
    (hsep : ∀ {w}, w ∉ Set.range emb → ∀ p : (axenovichGraph q hq1).Walk u₀ w,
      axenovichSharedVertex q hq1 ∈ p.support) :
    (axenovichGraph q hq1).IsBlock (Set.range emb) := by
  let e := emb.isoInduceRange
  rw [isBlock_iff]
  refine ⟨e.connected_iff.mp (connected_thetaGraph hq1), fun v ↦ ?_, fun C hconnC hcutC hsub ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective v; rw [e.isCutVertex_iff]; exact not_isCutVertex_thetaGraph hq x
  · apply Set.Subset.antisymm hsub; intro w hwC; by_contra hwNot
    have hsC : axenovichSharedVertex q hq1 ∈ C := hsub hs
    have hu₀C : u₀ ∈ C := hsub hu₀
    have hws : w ≠ axenovichSharedVertex q hq1 := fun h ↦ hwNot (h ▸ hs)
    apply hcutC ⟨axenovichSharedVertex q hq1, hsC⟩
    rw [isCutVertex_iff_exists_forall_walk_mem_support]
    refine ⟨⟨u₀, hu₀C⟩, ⟨w, hwC⟩, Subtype.coe_ne_coe.mp hus, Subtype.coe_ne_coe.mp hws,
      hconnC.preconnected _ _, fun p ↦ ?_⟩
    have hmem' : axenovichSharedVertex q hq1 ∈ p.support.map (Embedding.induce C).toHom :=
      Walk.support_map (Embedding.induce C).toHom p ▸ hsep hwNot (p.map (Embedding.induce C).toHom)
    obtain ⟨z, hz, hzs⟩ := List.mem_map.mp hmem'
    have hzeq : z = ⟨axenovichSharedVertex q hq1, hsC⟩ := Subtype.ext hzs
    exact hzeq ▸ hz

/-- For `2 ≤ q`, `Set.range (axenovichInl q hq)` is a block of `axenovichGraph q hq`. -/
theorem isBlock_range_axenovichInl {q : ℕ} (hq : 2 ≤ q) (hq1 : 1 ≤ q := by omega) :
    (axenovichGraph q hq1).IsBlock (Set.range (axenovichInl q hq1)) :=
  isBlock_range_gluedCopy hq hq1 (axenovichInl q hq1) ⟨_, rfl⟩
    (axenovichInl q hq1 (thetaMainPole q 0)) ⟨_, rfl⟩
    ((axenovichInl q hq1).injective.ne (thetaMainPole_ne_thetaSubdiv 0 ⟨0, hq1⟩ 0))
    fun {w} hwNot p ↦ mem_support_axenovichSharedVertex hq1 ⟨_, rfl⟩
      ((gluingVertex_eq_inl_or_inr (axenovichGluingIso q hq1) w).resolve_left hwNot) p

/-- For `2 ≤ q`, `Set.range (axenovichInr q hq)` is a block of `axenovichGraph q hq`. -/
theorem isBlock_range_axenovichInr {q : ℕ} (hq : 2 ≤ q) (hq1 : 1 ≤ q := by omega) :
    (axenovichGraph q hq1).IsBlock (Set.range (axenovichInr q hq1)) :=
  isBlock_range_gluedCopy hq hq1 (axenovichInr q hq1)
    (by rw [axenovichSharedVertex_eq_inr]; exact ⟨_, rfl⟩)
    (axenovichInr q hq1 (thetaMainPole q 1)) ⟨_, rfl⟩
    (by rw [axenovichSharedVertex_eq_inr]; exact (axenovichInr q hq1).injective.ne (by simp))
    fun {w} hwNot p ↦ by
      have hm := mem_support_axenovichSharedVertex hq1
        ((gluingVertex_eq_inl_or_inr (axenovichGluingIso q hq1) w).resolve_right hwNot)
        ⟨_, rfl⟩ p.reverse
      rwa [Walk.support_reverse, List.mem_reverse] at hm

/-- Complete block classification for `axenovichGraph q hq` (`2 ≤ q`). -/
theorem isBlock_axenovichGraph_iff {q : ℕ} (hq : 2 ≤ q) (hq1 : 1 ≤ q := by omega)
    {B : Set (GluingVertex (axenovichGluingIso q hq1))} :
    (axenovichGraph q hq1).IsBlock B ↔
      B = Set.range (axenovichInl q hq1) ∨ B = Set.range (axenovichInr q hq1) := by
  refine ⟨fun hB ↦ ?_, fun h ↦ h.elim (· ▸ isBlock_range_axenovichInl hq hq1)
    (· ▸ isBlock_range_axenovichInr hq hq1)⟩
  have hnt : Nontrivial (GluingVertex (axenovichGluingIso q hq1)) := by
    rw [← Fintype.one_lt_card_iff_nontrivial, card_axenovichVertex]; omega
  obtain ⟨u, huB, v, hvB, huv⟩ := hB.nontrivial_of_connected (connected_axenovichGraph q hq1)
  obtain ⟨w, hwB, hadj⟩ := hB.exists_adj_of_mem_of_ne huB hvB huv
  rcases hadj with ⟨a₁, a₂, rfl, rfl, hadj'⟩ | ⟨b₁, b₂, rfl, rfl, hadj'⟩
  · exact Or.inl <| hB.eq_of_adj_mem (isBlock_range_axenovichInl hq hq1)
      ((axenovichInl q hq1).map_rel_iff.mpr hadj') huB hwB ⟨a₁, rfl⟩ ⟨a₂, rfl⟩
  · exact Or.inr <| hB.eq_of_adj_mem (isBlock_range_axenovichInr hq hq1)
      ((axenovichInr q hq1).map_rel_iff.mpr hadj') huB hwB ⟨b₁, rfl⟩ ⟨b₂, rfl⟩

/-- Every block of `axenovichGraph q hq` (`2 ≤ q`) induces a graph isomorphic to `thetaGraph q`. -/
theorem iso_thetaGraph_of_isBlock_axenovichGraph {q : ℕ} (hq : 2 ≤ q) (hq1 : 1 ≤ q := by omega)
    {B : Set (GluingVertex (axenovichGluingIso q hq1))}
    (hB : (axenovichGraph q hq1).IsBlock B) :
    Nonempty ((axenovichGraph q hq1).induce B ≃g thetaGraph q) := by
  rcases (isBlock_axenovichGraph_iff hq hq1).mp hB with rfl | rfl
  · exact ⟨(axenovichInl q hq1).isoInduceRange.symm⟩
  · exact ⟨(axenovichInr q hq1).isoInduceRange.symm⟩

end AxenovichGraph

section LayerObstruction

private lemma step_erase_of_card_top {α : Type*} [DecidableEq α] {X Y : Finset α} {k : ℕ}
    (hk : 1 ≤ k) (hX : #X = k) (hY : #Y = k ∨ #Y = k - 1) (hadj : #(X ∆ Y) = 1) :
    #Y = k - 1 ∧ ∃ x ∈ X, Y = X.erase x := by
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff] at hadj
  have hA := Finset.card_sdiff_add_card_inter X Y
  have hB := Finset.inter_comm Y X ▸ Finset.card_sdiff_add_card_inter Y X
  have hsub : Y ⊆ X := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (by omega))
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by omega : #(X \ Y) = 1)
  have hxmem : x ∈ X ∧ x ∉ Y := Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)
  refine ⟨by omega, x, hxmem.1, Finset.ext fun z ↦ ?_⟩; rw [Finset.mem_erase]
  exact ⟨fun hz ↦ ⟨fun hzx ↦ hxmem.2 (hzx ▸ hz), hsub hz⟩, fun ⟨hzx, hzX⟩ ↦ by_contra fun hzY ↦
    hzx (Finset.mem_singleton.mp (hx ▸ Finset.mem_sdiff.mpr ⟨hzX, hzY⟩))⟩

private lemma step_insert_of_card_bot {α : Type*} [DecidableEq α] {X Y : Finset α} {k : ℕ}
    (hk : 1 ≤ k) (hX : #X = k - 1) (hY : #Y = k ∨ #Y = k - 1) (hadj : #(X ∆ Y) = 1) :
    #Y = k ∧ ∃ x ∉ X, Y = insert x X := by
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff] at hadj
  have hA := Finset.card_sdiff_add_card_inter X Y
  have hB := Finset.inter_comm Y X ▸ Finset.card_sdiff_add_card_inter Y X
  have hsub : X ⊆ Y := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (by omega))
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by omega : #(Y \ X) = 1)
  have hxmem : x ∈ Y ∧ x ∉ X := Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)
  refine ⟨by omega, x, hxmem.2, Finset.ext fun z ↦ ?_⟩; rw [Finset.mem_insert]
  exact ⟨fun hzY ↦ if hzX : z ∈ X then Or.inr hzX else
      Or.inl (Finset.mem_singleton.mp (hx ▸ Finset.mem_sdiff.mpr ⟨hzY, hzX⟩)),
    fun h ↦ h.elim (fun hzx ↦ hzx ▸ hxmem.1) fun hzX ↦ hsub hzX⟩

private lemma card_sdiff_eq_one_of_forall_subset_pair {α : Type*} [DecidableEq α] {q : ℕ}
    (hq : 3 ≤ q) {S : Finset α} (hSne : S.Nonempty) (x z : Fin q → α)
    (hx : Function.Injective x) (hsub : ∀ i, S ⊆ {x i, z i}) : #S = 1 := by
  have hle2 : #S ≤ 2 := (Finset.card_le_card (hsub ⟨0, by omega⟩)).trans (Finset.card_insert_le _ _)
  have hpos : 0 < #S := hSne.card_pos
  have hne2 : #S ≠ 2 := fun h2 ↦ by
    have hx_mem (i : Fin q) : x i ∈ S := by_contra fun hnot ↦ by
      have hsub1 : S ⊆ {z i} := fun u hu ↦
        (Finset.mem_insert.mp (hsub i hu)).resolve_left fun hux ↦ hnot (hux ▸ hu)
      have hle1 : #S ≤ 1 := (Finset.card_le_card hsub1).trans (by simp)
      omega
    have hc := Finset.card_le_card (s := Finset.univ.image x) (t := S) fun u hu ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu; exact hx_mem i
    rw [Finset.card_image_of_injective _ hx, Finset.card_fin] at hc; omega
  omega

private lemma thetaGraph_layer_mainPole_symmDiff_top {α : Type*} [DecidableEq α] {q k : ℕ}
    (hq : 3 ≤ q) (hk : 1 ≤ k)
    {f : OneSubdivVertex (completeBipartiteGraph (Fin q) (Fin 2)) → Finset α}
    (hinj : Function.Injective f) (hlayer : ∀ v, #(f v) = k ∨ #(f v) = k - 1)
    (hadj : ∀ {u v}, (thetaGraph q).Adj u v → #(f u ∆ f v) = 1)
    (ha_top : #(f (thetaMainPole q 0)) = k) :
    #(f (thetaMainPole q 0)) = #(f (thetaMainPole q 1)) ∧
      #(f (thetaMainPole q 0) ∆ f (thetaMainPole q 1)) = 2 := by
  have hleg (i : Fin q) : ∃ x z : α,
      f (thetaSubdiv q i 0) = (f (thetaMainPole q 0)).erase x ∧ #(f (thetaMainPole q 1)) = k ∧
        f (thetaMainPole q 0) \ f (thetaMainPole q 1) ⊆ {x, z} := by
    obtain ⟨hb0_c, x, -, hb0_eq⟩ := step_erase_of_card_top hk ha_top
      (hlayer (thetaSubdiv q i 0)) (hadj (thetaMainPole_adj_thetaSubdiv q i 0))
    obtain ⟨hc_c, _, -, hc_eq⟩ := step_insert_of_card_bot hk hb0_c
      (hlayer (thetaSidePole q i)) (hadj (thetaSidePole_adj_thetaSubdiv q i 0).symm)
    obtain ⟨hb1_c, z, -, hb1_eq⟩ := step_erase_of_card_top hk hc_c
      (hlayer (thetaSubdiv q i 1)) (hadj (thetaSidePole_adj_thetaSubdiv q i 1))
    obtain ⟨ha'_c, _, -, ha'_eq⟩ := step_insert_of_card_bot hk hb1_c
      (hlayer (thetaMainPole q 1)) (hadj (thetaMainPole_adj_thetaSubdiv q i 1).symm)
    refine ⟨x, z, hb0_eq, ha'_c, fun u hu ↦ ?_⟩
    obtain ⟨hua, huna'⟩ := Finset.mem_sdiff.mp hu
    rw [Finset.mem_insert, Finset.mem_singleton]; by_contra! hne
    exact huna' (ha'_eq ▸ Finset.mem_insert_of_mem (hb1_eq ▸ Finset.mem_erase.mpr
      ⟨hne.2, hc_eq ▸ Finset.mem_insert_of_mem (hb0_eq ▸ Finset.mem_erase.mpr ⟨hne.1, hua⟩)⟩))
  have hcard_eq : #(f (thetaMainPole q 0)) = #(f (thetaMainPole q 1)) :=
    ha_top.trans (Classical.choose_spec (Classical.choose_spec (hleg ⟨0, by omega⟩))).2.1.symm
  have hne_sdiff : (f (thetaMainPole q 0) \ f (thetaMainPole q 1)).Nonempty :=
    Finset.sdiff_nonempty.mpr fun hsub ↦
      hinj.ne (by simp) (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm))
  let xMap (i : Fin q) : α := Classical.choose (hleg i)
  let zMap (i : Fin q) : α := Classical.choose (Classical.choose_spec (hleg i))
  have hx_inj : Function.Injective xMap := fun i j hij ↦ by
    have hi := (Classical.choose_spec (Classical.choose_spec (hleg i))).1
    have hj := (Classical.choose_spec (Classical.choose_spec (hleg j))).1
    change f (thetaSubdiv q i 0) = (f (thetaMainPole q 0)).erase (xMap i) at hi
    change f (thetaSubdiv q j 0) = (f (thetaMainPole q 0)).erase (xMap j) at hj
    exact (thetaSubdiv_inj.mp (hinj (by rw [hi, hj, hij]))).1
  have hs1 := card_sdiff_eq_one_of_forall_subset_pair hq hne_sdiff xMap zMap hx_inj
    fun i ↦ (Classical.choose_spec (Classical.choose_spec (hleg i))).2.2
  have hA := Finset.card_sdiff_add_card_inter (f (thetaMainPole q 0)) (f (thetaMainPole q 1))
  have hB := Finset.inter_comm (f (thetaMainPole q 1)) (f (thetaMainPole q 0)) ▸
    Finset.card_sdiff_add_card_inter (f (thetaMainPole q 1)) (f (thetaMainPole q 0))
  refine ⟨hcard_eq, ?_⟩
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]; omega

/-- **Hypercube-Layer Main-Pole Distance Theorem** (`[AMW]`): in any injective homomorphism of
`thetaGraph q` (`3 ≤ q`) into the $k$-th hypercube layer (`#f(v) ∈ {k, k - 1}` with unit
symmetric-difference edges), the images of the two main poles lie in the same vertex layer and have
symmetric difference of cardinality `2`. -/
theorem thetaGraph_layer_mainPole_symmDiff {α : Type*} [DecidableEq α] {q k : ℕ}
    (hq : 3 ≤ q) (hk : 1 ≤ k)
    {f : OneSubdivVertex (completeBipartiteGraph (Fin q) (Fin 2)) → Finset α}
    (hinj : Function.Injective f) (hlayer : ∀ v, #(f v) = k ∨ #(f v) = k - 1)
    (hadj : ∀ {u v}, (thetaGraph q).Adj u v → #(f u ∆ f v) = 1) :
    #(f (thetaMainPole q 0)) = #(f (thetaMainPole q 1)) ∧
      #(f (thetaMainPole q 0) ∆ f (thetaMainPole q 1)) = 2 := by
  rcases hlayer (thetaMainPole q 0) with ha_top | ha_bot
  · exact thetaGraph_layer_mainPole_symmDiff_top hq hk hinj hlayer hadj ha_top
  · -- Complement inside the finite union `U` of all vertex images to reduce to the top case.
    classical
    let U : Finset α := Finset.univ.biUnion f
    have hsubU (v) : f v ⊆ U := Finset.subset_biUnion_of_mem f (Finset.mem_univ v)
    let g (v) : Finset α := U \ f v
    have hcard_g (v) : #(g v) + #(f v) = #U := Finset.card_sdiff_add_card_eq_card (hsubU v)
    have hsymm_g (u v) : g u ∆ g v = f u ∆ f v := Finset.ext fun z ↦ by
      simp only [g, Finset.mem_symmDiff, Finset.mem_sdiff]
      exact ⟨fun h ↦ h.elim (fun ⟨⟨hzU, hnf⟩, hg⟩ ↦ Or.inr ⟨by_contra fun hnv ↦ hg ⟨hzU, hnv⟩, hnf⟩)
          fun ⟨⟨hzU, hnv⟩, hg⟩ ↦ Or.inl ⟨by_contra fun hnu ↦ hg ⟨hzU, hnu⟩, hnv⟩,
        fun h ↦ h.elim (fun ⟨hfu, hnfv⟩ ↦ Or.inr ⟨⟨hsubU u hfu, hnfv⟩, fun ⟨_, h⟩ ↦ h hfu⟩)
          fun ⟨hfv, hnfu⟩ ↦ Or.inl ⟨⟨hsubU v hfv, hnfu⟩, fun ⟨_, h⟩ ↦ h hfv⟩⟩
    have hinj_g : Function.Injective g := fun u v hgv ↦ hinj <| Finset.ext fun z ↦ by
      have hz := Finset.ext_iff.mp hgv z; simp only [g, Finset.mem_sdiff] at hz
      exact ⟨fun hfu ↦ by_contra fun hnfv ↦ (hz.mpr ⟨hsubU u hfu, hnfv⟩).2 hfu,
        fun hfv ↦ by_contra fun hnfu ↦ (hz.mp ⟨hsubU v hfv, hnfu⟩).2 hfv⟩
    have hk_le_U : k ≤ #U := by
      have hc := Finset.card_le_card (hsubU (thetaSubdiv q ⟨0, by omega⟩ 0))
      have hb0 := (step_insert_of_card_bot hk ha_bot (hlayer (thetaSubdiv q ⟨0, by omega⟩ 0))
        (hadj (thetaMainPole_adj_thetaSubdiv q ⟨0, by omega⟩ 0))).1; omega
    let k' := #U + 1 - k
    have hk' : 1 ≤ k' := by omega
    have hlayer_g (v) : #(g v) = k' ∨ #(g v) = k' - 1 := by
      have hcg := hcard_g v
      exact (hlayer v).elim (fun hv ↦ Or.inr (by omega)) (fun hv ↦ Or.inl (by omega))
    have ha_top_g : #(g (thetaMainPole q 0)) = k' := by
      have hcg := hcard_g (thetaMainPole q 0); omega
    obtain ⟨_, hsymm2⟩ := thetaGraph_layer_mainPole_symmDiff_top hq hk' hinj_g hlayer_g
      (fun h ↦ by rw [hsymm_g]; exact hadj h) ha_top_g
    rw [hsymm_g] at hsymm2
    have hc0 := hcard_g (thetaMainPole q 0); have hc1 := hcard_g (thetaMainPole q 1)
    exact ⟨by omega, hsymm2⟩

/-- **Top-Pole Triangle-Extension Lemma**: in any injective hypercube-layer homomorphism of
`thetaGraph q` (`3 ≤ q`) whose main poles lie in the top layer (`#f(thetaMainPole q 0) = k`), some
leg `i` forces three top $k$-sets `{u₁, u₃} ∪ A`, `{u₂, u₃} ∪ A`, and `{u₁, u₂} ∪ A`. -/
theorem thetaGraph_layer_exists_triangle_extension {α : Type*} [DecidableEq α] {q k : ℕ}
    (hq : 3 ≤ q) (hk : 1 ≤ k)
    {f : OneSubdivVertex (completeBipartiteGraph (Fin q) (Fin 2)) → Finset α}
    (hinj : Function.Injective f) (hlayer : ∀ v, #(f v) = k ∨ #(f v) = k - 1)
    (hadj : ∀ {u v}, (thetaGraph q).Adj u v → #(f u ∆ f v) = 1)
    (htop : #(f (thetaMainPole q 0)) = k) :
    ∃ (i : Fin q) (u₁ u₂ u₃ : α) (A : Finset α),
      u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧ u₁ ∉ A ∧ u₂ ∉ A ∧ u₃ ∉ A ∧ #A + 2 = k ∧
      f (thetaMainPole q 0) = insert u₁ (insert u₃ A) ∧
      f (thetaMainPole q 1) = insert u₂ (insert u₃ A) ∧
      f (thetaSidePole q i) = insert u₁ (insert u₂ A) := by
  obtain ⟨hcard_eq, hsymm⟩ := thetaGraph_layer_mainPole_symmDiff hq hk hinj hlayer hadj
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff] at hsymm
  have hA_cnt := Finset.card_sdiff_add_card_inter (f (thetaMainPole q 0)) (f (thetaMainPole q 1))
  have hB_cnt := Finset.inter_comm (f (thetaMainPole q 1)) (f (thetaMainPole q 0)) ▸
    Finset.card_sdiff_add_card_inter (f (thetaMainPole q 1)) (f (thetaMainPole q 0))
  have hspos : 0 < #(f (thetaMainPole q 0) \ f (thetaMainPole q 1)) :=
    (Finset.sdiff_nonempty.mpr fun hsub ↦
      hinj.ne (by simp) (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm))).card_pos
  obtain ⟨u₁, hu₁_eq⟩ :=
    Finset.card_eq_one.mp (by omega : #(f (thetaMainPole q 0) \ f (thetaMainPole q 1)) = 1)
  obtain ⟨u₂, hu₂_eq⟩ :=
    Finset.card_eq_one.mp (by omega : #(f (thetaMainPole q 1) \ f (thetaMainPole q 0)) = 1)
  have hu₁_mem := Finset.mem_sdiff.mp (hu₁_eq ▸ Finset.mem_singleton_self u₁)
  have hu₂_mem := Finset.mem_sdiff.mp (hu₂_eq ▸ Finset.mem_singleton_self u₂)
  let B := f (thetaMainPole q 0) ∩ f (thetaMainPole q 1)
  have ha_B : f (thetaMainPole q 0) = insert u₁ B := Finset.ext fun z ↦ by
    rw [Finset.mem_insert, Finset.mem_inter]
    exact ⟨fun hza ↦ if hza' : z ∈ f (thetaMainPole q 1) then Or.inr ⟨hza, hza'⟩
        else Or.inl (Finset.mem_singleton.mp (hu₁_eq ▸ Finset.mem_sdiff.mpr ⟨hza, hza'⟩)),
      fun h ↦ h.elim (· ▸ hu₁_mem.1) And.left⟩
  have ha'_B : f (thetaMainPole q 1) = insert u₂ B := Finset.ext fun z ↦ by
    rw [Finset.mem_insert, Finset.mem_inter]
    exact ⟨fun hza' ↦ if hza : z ∈ f (thetaMainPole q 0) then Or.inr ⟨hza, hza'⟩
        else Or.inl (Finset.mem_singleton.mp (hu₂_eq ▸ Finset.mem_sdiff.mpr ⟨hza', hza⟩)),
      fun h ↦ h.elim (· ▸ hu₂_mem.1) And.right⟩
  have hu₁_not_B : u₁ ∉ B := fun h ↦ hu₁_mem.2 (Finset.mem_inter.mp h).2
  have hu₂_not_B : u₂ ∉ B := fun h ↦ hu₂_mem.2 (Finset.mem_inter.mp h).1
  have hu12 : u₁ ≠ u₂ := fun h ↦ hu₁_mem.2 (h ▸ hu₂_mem.1)
  let j₀ : Fin q := ⟨0, by omega⟩; let j₁ : Fin q := ⟨1, by omega⟩
  obtain ⟨_, x₀, hx₀a, hb00⟩ := step_erase_of_card_top hk htop (hlayer (thetaSubdiv q j₀ 0))
    (hadj (thetaMainPole_adj_thetaSubdiv q j₀ 0))
  obtain ⟨_, x₁, hx₁a, hb10⟩ := step_erase_of_card_top hk htop (hlayer (thetaSubdiv q j₁ 0))
    (hadj (thetaMainPole_adj_thetaSubdiv q j₁ 0))
  have hx01 : x₀ ≠ x₁ := fun h ↦ by
    have hfb : f (thetaSubdiv q j₀ 0) = f (thetaSubdiv q j₁ 0) := by rw [hb00, hb10, h]
    exact absurd (congrArg Fin.val (thetaSubdiv_inj.mp (hinj hfb)).1) (by simp [j₀, j₁])
  obtain ⟨i, u₃, hu₃a, hb_i0, hu31⟩ : ∃ (i : Fin q) (u₃ : α),
      u₃ ∈ f (thetaMainPole q 0) ∧
        f (thetaSubdiv q i 0) = (f (thetaMainPole q 0)).erase u₃ ∧ u₃ ≠ u₁ :=
    if h0 : x₀ ≠ u₁ then ⟨j₀, x₀, hx₀a, hb00, h0⟩
    else ⟨j₁, x₁, hx₁a, hb10, (not_ne_iff.mp h0) ▸ hx01.symm⟩
  have hu₃B : u₃ ∈ B := (Finset.mem_insert.mp (ha_B ▸ hu₃a)).resolve_left hu31
  let A := B.erase u₃
  have hu₃_not_A : u₃ ∉ A := Finset.notMem_erase u₃ B
  have hu₁_not_A : u₁ ∉ A := fun h ↦ hu₁_not_B (Finset.mem_of_mem_erase h)
  have hu₂_not_A : u₂ ∉ A := fun h ↦ hu₂_not_B (Finset.mem_of_mem_erase h)
  have hu23 : u₂ ≠ u₃ := fun h ↦ hu₂_not_B (h ▸ hu₃B)
  have ha_A : f (thetaMainPole q 0) = insert u₁ (insert u₃ A) := by
    rw [ha_B, ← Finset.insert_erase hu₃B]
  have ha'_A : f (thetaMainPole q 1) = insert u₂ (insert u₃ A) := by
    rw [ha'_B, ← Finset.insert_erase hu₃B]
  have hcard_A : #A + 2 = k := by
    have hc := htop
    rw [ha_A, Finset.card_insert_of_notMem (by simp [hu31.symm, hu₁_not_A]),
      Finset.card_insert_of_notMem hu₃_not_A] at hc; omega
  have hb_i0_eq : f (thetaSubdiv q i 0) = insert u₁ A := by
    rw [hb_i0, ha_A]; ext z; simp only [Finset.mem_erase, Finset.mem_insert]
    exact ⟨fun ⟨hzu3, hz⟩ ↦ hz.elim Or.inl fun h2 ↦ Or.inr (h2.resolve_left hzu3),
      fun h ↦ h.elim (fun h1 ↦ ⟨h1 ▸ hu31.symm, Or.inl h1⟩)
        fun hzA ↦ ⟨fun h3 ↦ hu₃_not_A (h3 ▸ hzA), Or.inr (Or.inr hzA)⟩⟩
  have hb_i0_card : #(f (thetaSubdiv q i 0)) = k - 1 := by
    rw [hb_i0_eq, Finset.card_insert_of_notMem hu₁_not_A]; omega
  obtain ⟨hc_card, y, hy_not, hc_eq⟩ := step_insert_of_card_bot hk hb_i0_card
    (hlayer (thetaSidePole q i)) (hadj (thetaSidePole_adj_thetaSubdiv q i 0).symm)
  obtain ⟨hb_i1_card, z, -, hb_i1_eq⟩ := step_erase_of_card_top hk hc_card
    (hlayer (thetaSubdiv q i 1)) (hadj (thetaSidePole_adj_thetaSubdiv q i 1))
  obtain ⟨-, w, -, ha'_step⟩ := step_insert_of_card_bot hk hb_i1_card
    (hlayer (thetaMainPole q 1)) (hadj (thetaMainPole_adj_thetaSubdiv q i 1).symm)
  have hsub_a' : (f (thetaSidePole q i)).erase z ⊆ f (thetaMainPole q 1) := by
    rw [← hb_i1_eq, ha'_step]; exact Finset.subset_insert _ _
  have hzu₁ : z = u₁ := by_contra fun hne ↦ hu₁_mem.2 <| hsub_a' <|
    Finset.mem_erase.mpr ⟨Ne.symm hne, by rw [hc_eq, hb_i0_eq]; simp⟩
  have hy_ne_u₁ : y ≠ u₁ := fun h ↦ hy_not (by rw [hb_i0_eq, h]; simp)
  have hy_not_A : y ∉ A := fun h ↦ hy_not (by rw [hb_i0_eq]; exact Finset.mem_insert_of_mem h)
  have hy_in_a' : y ∈ f (thetaMainPole q 1) :=
    hsub_a' (by rw [hzu₁, Finset.mem_erase, hc_eq]; exact ⟨hy_ne_u₁, Finset.mem_insert_self _ _⟩)
  have hy_ne_u₃ : y ≠ u₃ := fun h ↦ thetaSidePole_ne_thetaMainPole i 0
    (hinj (by rw [hc_eq, hb_i0_eq, h, ha_A, Finset.insert_comm]))
  have hy_eq_u₂ : y = u₂ := by
    rw [ha'_A, Finset.mem_insert, Finset.mem_insert] at hy_in_a'
    exact hy_in_a'.elim id fun h ↦ False.elim (h.elim hy_ne_u₃ hy_not_A)
  exact ⟨i, u₁, u₂, u₃, A, hu12, hu31.symm, hu23, hu₁_not_A, hu₂_not_A, hu₃_not_A,
    hcard_A, ha_A, ha'_A, by rw [hc_eq, hb_i0_eq, hy_eq_u₂, Finset.insert_comm]⟩

/-- No `k`-coloring `χ : α → Fin k` can be injective on every top `k`-set of a hypercube-layer
embedding of `thetaGraph q` (`3 ≤ q`) whose main poles lie in the top layer. -/
theorem not_exists_partColoring_thetaGraph_layer_of_top_mainPole {α : Type*} [DecidableEq α]
    {q k : ℕ} (hq : 3 ≤ q) (hk : 1 ≤ k)
    {f : OneSubdivVertex (completeBipartiteGraph (Fin q) (Fin 2)) → Finset α}
    (hinj : Function.Injective f) (hlayer : ∀ v, #(f v) = k ∨ #(f v) = k - 1)
    (hadj : ∀ {u v}, (thetaGraph q).Adj u v → #(f u ∆ f v) = 1)
    (htop : #(f (thetaMainPole q 0)) = k) :
    ¬∃ χ : α → Fin k, ∀ v, #(f v) = k → Set.InjOn χ (f v : Set α) := by
  obtain ⟨i, u₁, u₂, u₃, A, hu12, hu13, hu23, hu₁A, hu₂A, hu₃A, hcardA, ha, ha', hc⟩ :=
    thetaGraph_layer_exists_triangle_extension hq hk hinj hlayer hadj htop
  rintro ⟨χ, hχ⟩
  have hia : Set.InjOn χ (insert u₁ (insert u₃ A) : Finset α) := ha ▸ hχ (thetaMainPole q 0) htop
  have hia' : Set.InjOn χ (insert u₂ (insert u₃ A) : Finset α) := ha' ▸ hχ (thetaMainPole q 1) (by
    rw [ha', Finset.card_insert_of_notMem (by simp [hu23, hu₂A]),
      Finset.card_insert_of_notMem hu₃A]; omega)
  have hic : Set.InjOn χ (insert u₁ (insert u₂ A) : Finset α) := hc ▸ hχ (thetaSidePole q i) (by
    rw [hc, Finset.card_insert_of_notMem (by simp [hu12, hu₁A]),
      Finset.card_insert_of_notMem hu₂A]; omega)
  let S : Finset α := insert u₁ (insert u₂ (insert u₃ A))
  have hcardS : #S = k + 1 := by
    dsimp [S]; rw [Finset.card_insert_of_notMem (by simp [hu12, hu13, hu₁A]),
      Finset.card_insert_of_notMem (by simp [hu23, hu₂A]), Finset.card_insert_of_notMem hu₃A]
    omega
  have hinjS : Set.InjOn χ (S : Set α) := fun x hx y hy hxy ↦ by
    dsimp [S] at hx hy; rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_insert] at hx hy
    rcases hx with rfl | rfl | hx3 <;> rcases hy with rfl | rfl | hy3
    · rfl
    · exact hic (by simp) (by simp) hxy
    · exact hia (by simp) (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hy3)) hxy
    · exact hic (by simp) (by simp) hxy
    · rfl
    · exact hia' (by simp) (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hy3)) hxy
    · exact hia (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx3)) (by simp) hxy
    · exact hia' (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx3)) (by simp) hxy
    · exact hia (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx3))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hy3)) hxy
  have hle : #(S.image χ) ≤ Fintype.card (Fin k) := Finset.card_le_univ _
  rw [Finset.card_image_of_injOn hinjS, hcardS, Fintype.card_fin] at hle; omega

/-- **Partite-Representation Obstruction for $H(q)$** (`3 ≤ q`): in *any* injective homomorphism of
`axenovichGraph q hq` into the $k$-th hypercube layer (`#f(v) ∈ {k, k - 1}` with unit
symmetric-difference edges), no `k`-coloring `χ : α → Fin k` can be injective on every top `k`-set
`f v` (`#(f v) = k`). -/
theorem not_exists_partColoring_axenovichGraph_layer {α : Type*} [DecidableEq α]
    {q k : ℕ} (hq : 3 ≤ q) (hq1 : 1 ≤ q := by omega) (hk : 1 ≤ k)
    {f : GluingVertex (axenovichGluingIso q hq1) → Finset α}
    (hinj : Function.Injective f) (hlayer : ∀ v, #(f v) = k ∨ #(f v) = k - 1)
    (hadj : ∀ {u v}, (axenovichGraph q hq1).Adj u v → #(f u ∆ f v) = 1) :
    ¬∃ χ : α → Fin k, ∀ v, #(f v) = k → Set.InjOn χ (f v : Set α) := by
  rintro ⟨χ, hχ⟩
  have htop_or_top :
      #(f (axenovichInl q hq1 (thetaMainPole q 0))) = k ∨
      #(f (axenovichInr q hq1 (thetaMainPole q 0))) = k :=
    (hlayer (axenovichInl q hq1 (thetaMainPole q 0))).imp id fun h1 ↦
      (step_insert_of_card_bot hk h1 (hlayer (axenovichInr q hq1 (thetaMainPole q 0)))
        (hadj (adj_axenovichGraph_mainPoles q hq1))).1
  rcases htop_or_top with htop₁ | htop₂
  · exact not_exists_partColoring_thetaGraph_layer_of_top_mainPole hq hk
      (hinj.comp (axenovichInl q hq1).injective) (fun v ↦ hlayer (axenovichInl q hq1 v))
      (fun h ↦ hadj ((axenovichInl q hq1).map_rel_iff.mpr h)) htop₁
      ⟨χ, fun v hv ↦ hχ (axenovichInl q hq1 v) hv⟩
  · exact not_exists_partColoring_thetaGraph_layer_of_top_mainPole hq hk
      (hinj.comp (axenovichInr q hq1).injective) (fun v ↦ hlayer (axenovichInr q hq1 v))
      (fun h ↦ hadj ((axenovichInr q hq1).map_rel_iff.mpr h)) htop₂
      ⟨χ, fun v hv ↦ hχ (axenovichInr q hq1 v) hv⟩

end LayerObstruction

section AxenovichConsequences

/-- For `1 ≤ q`, `axenovichGraph q hq` is cubical. -/
theorem isCubical_axenovichGraph (q : ℕ) (hq : 1 ≤ q) : (axenovichGraph q hq).IsCubical :=
  isCubical_iff_isContained_hypercubeGraph.mpr
    ⟨2 * q + 4, ⟨(axenovichHypercubeEmb q hq).toCopy⟩⟩

/-- Havel–Morávek nice `(2 * q + 4)`-edge-coloring of `axenovichGraph q hq` using disjoint sets of
`q + 2` colors on $\Theta_1$ and $\Theta_2$. -/
noncomputable def axenovichNiceEdgeColoring (q : ℕ) (hq : 1 ≤ q) :
    (axenovichGraph q hq).edgeSet → Fin (2 * q + 4) :=
  hypercubeEmbEdgeColoring (axenovichHypercubeEmb q hq)

/-- `axenovichNiceEdgeColoring q hq` is a nice edge-coloring of `axenovichGraph q hq`. -/
theorem isNiceEdgeColoring_axenovichNiceEdgeColoring (q : ℕ) (hq : 1 ≤ q) :
    IsNiceEdgeColoring (axenovichNiceEdgeColoring q hq) :=
  isNiceEdgeColoring_hypercubeEmbEdgeColoring (axenovichHypercubeEmb q hq)

/-- For `2 ≤ q`, every block of `axenovichGraph q hq` admits a partite representation. -/
theorem hasPartiteRep_induce_of_isBlock_axenovichGraph {q : ℕ} (hq : 2 ≤ q)
    (hq1 : 1 ≤ q := by omega) {B : Set (GluingVertex (axenovichGluingIso q hq1))}
    (hB : (axenovichGraph q hq1).IsBlock B) :
    ((axenovichGraph q hq1).induce B).HasPartiteRep := by
  obtain ⟨e⟩ := iso_thetaGraph_of_isBlock_axenovichGraph hq hq1 hB
  exact e.hasPartiteRep_iff.mpr (hasPartiteRep_thetaGraph q)

/-- For `3 ≤ q`, `axenovichGraph q hq` admits no partite representation. -/
theorem not_hasPartiteRep_axenovichGraph {q : ℕ} (hq : 3 ≤ q) (hq1 : 1 ≤ q := by omega) :
    ¬(axenovichGraph q hq1).HasPartiteRep := by
  rintro ⟨k, n, ⟨rep⟩⟩
  exact not_exists_partColoring_axenovichGraph_layer hq hq1 rep.hk rep.injective rep.mem_layers
    (fun h ↦ setHypercubeGraph_adj_iff_symmDiff_card.mp (rep.map_adj_setHypercubeGraph h))
    ⟨rep.part, rep.injOn_part⟩

end AxenovichConsequences

end Papers.arxiv_2308_11366
