module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yair Caro, Josef Lauri, Xandru Mifsud,
   Raphael Yuster, Christina Zarb, "Flip colouring of graphs", arXiv:2312.08777 (v1),
   https://arxiv.org/abs/2312.08777v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.Factorization
public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Papers.arxiv_2312_08777.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Coloured Cartesian Products and Bipartite Factorizations

Formalization of Section 2 of Caro, Lauri, Mifsud, Yuster, and Zarb,
*Flip colouring of graphs* (`arXiv:2312.08777v1`), together with the cyclic $1$-factorization of
complete bipartite graphs $K_{m, m}$ used in Sections 3 and 5.

## Main declarations

- **Inherited edge-colourings (`sec:ccp`)**: `boxProdEdgeLabeling`, `piBoxProdEdgeLabeling`,
  `labelGraph_boxProdEdgeLabeling`, `labelGraph_piBoxProdEdgeLabeling`.
- **Additivity of colour degrees and neighbourhood edge counts (`lem:CPColourLemma`)**:
  `colorDeg_boxProd`, `colorClosedNeighEdges_boxProd`, `closedNeighEdgeCount_boxProd`,
  `openNeighEdgeCount_boxProd`, `colorDeg_piBoxProd`, `colorClosedNeighEdges_piBoxProd`.
- **Coloured Cartesian product lemmas and applications (`lem:CCPL1`, `lem:CCPL2`)**:
  `ccpl1`, `ccpl2_i`, `ccpl2_ii`, `ccpl2_iii`, `ccpl2_iv`,
  `isSeqFlipGraph_boxProd_of_isConstantLink`, `isSeqFlipGraph_boxProd_of_isLocallyRegular`,
  `isSeqFlipGraph_boxProd_of_isRCConstant`.
- **Cyclic $1$-factorization of $K_{m, m}$**: `completeBipartiteGraph`,
  `isKFactorization_completeBipartiteGraph`, `bipartiteRegularSubgraph`,
  `completeBipartiteTwoColoring`.
-/

@[expose] public section

namespace Papers.arxiv_2312_08777

open SimpleGraph Finset

section BinaryInheritedColoring

variable {V W K : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Inherited edge-colouring of the binary Cartesian product `G □ H`: edges along `G` inherit
their colour from `CG` and edges along `H` inherit their colour from `CH`. -/
noncomputable def boxProdEdgeLabeling (CG : G.EdgeLabeling K) (CH : H.EdgeLabeling K) :
    (G □ H).EdgeLabeling K :=
  EdgeLabeling.mk
    (fun x y h ↦
      let _ := Classical.dec (G.Adj x.1 y.1)
      if hG : G.Adj x.1 y.1 then CG.get x.1 y.1 hG
      else CH.get x.2 y.2 ((boxProd_adj.mp h).resolve_left fun h' ↦ hG h'.1).1)
    (fun x y _ ↦ by
      classical
      by_cases hG : G.Adj x.1 y.1
      · have hG' : G.Adj y.1 x.1 := hG.symm
        simp only [hG, hG', ↓reduceDIte]; exact CG.get_comm x.1 y.1 hG'
      · have hG' : ¬ G.Adj y.1 x.1 := fun h1 ↦ hG h1.symm
        simp only [hG, hG', ↓reduceDIte]; exact CH.get_comm x.2 y.2 _)

/-- Evaluation of `boxProdEdgeLabeling` on a `G`-direction edge `(u₁, v) ~ (u₂, v)`. -/
@[simp]
theorem boxProdEdgeLabeling_get_left (CG : G.EdgeLabeling K) (CH : H.EdgeLabeling K)
    {u₁ u₂ : V} (v : W) (hG : G.Adj u₁ u₂) :
    (boxProdEdgeLabeling CG CH).get (u₁, v) (u₂, v) (boxProd_adj_left.mpr hG) =
      CG.get u₁ u₂ hG := by
  classical
  simp only [boxProdEdgeLabeling, EdgeLabeling.get_mk, hG, ↓reduceDIte]

/-- Evaluation of `boxProdEdgeLabeling` on an `H`-direction edge `(u, v₁) ~ (u, v₂)`. -/
@[simp]
theorem boxProdEdgeLabeling_get_right (CG : G.EdgeLabeling K) (CH : H.EdgeLabeling K)
    (u : V) {v₁ v₂ : W} (hH : H.Adj v₁ v₂) :
    (boxProdEdgeLabeling CG CH).get (u, v₁) (u, v₂) (boxProd_adj_right.mpr hH) =
      CH.get v₁ v₂ hH := by
  classical
  have hG : ¬ G.Adj u u := G.irrefl
  simp only [boxProdEdgeLabeling, EdgeLabeling.get_mk, hG, ↓reduceDIte]

/-- Each colour class of `boxProdEdgeLabeling CG CH` is the Cartesian product of the
corresponding colour classes of `CG` and `CH`. -/
theorem labelGraph_boxProdEdgeLabeling (CG : G.EdgeLabeling K) (CH : H.EdgeLabeling K) (j : K) :
    (boxProdEdgeLabeling CG CH).labelGraph j = CG.labelGraph j □ CH.labelGraph j := by
  ext ⟨u₁, v₁⟩ ⟨u₂, v₂⟩
  simp only [EdgeLabeling.labelGraph_adj, ← EdgeLabeling.get_eq, boxProd_adj]
  constructor
  · rintro ⟨h, hc⟩
    rcases h with ⟨hG, hv⟩ | ⟨hH, hu⟩
    · subst hv; exact Or.inl ⟨⟨hG, (boxProdEdgeLabeling_get_left CG CH v₁ hG).symm.trans hc⟩, rfl⟩
    · subst hu; exact Or.inr ⟨⟨hH, (boxProdEdgeLabeling_get_right CG CH u₁ hH).symm.trans hc⟩, rfl⟩
  · rintro (⟨⟨hG, hc⟩, hv⟩ | ⟨⟨hH, hc⟩, hu⟩)
    · subst hv
      exact ⟨boxProd_adj_left.mpr hG, (boxProdEdgeLabeling_get_left CG CH v₁ hG).trans hc⟩
    · subst hu
      exact ⟨boxProd_adj_right.mpr hH, (boxProdEdgeLabeling_get_right CG CH u₁ hH).trans hc⟩

end BinaryInheritedColoring

section PiInheritedColoring

private lemma piBoxProdAdj_choose_eq {ι : Type*} {V : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} {x y : ∀ i, V i} (h : (piBoxProd G).Adj x y)
    {i : ι} (hadj : (G i).Adj (x i) (y i)) :
    (piBoxProd_adj.mp h).choose = i := by
  by_contra hne; exact hadj.ne ((piBoxProd_adj.mp h).choose_spec.2 i (Ne.symm hne))

/-- Inherited edge-colouring of the indexed Cartesian box product `SimpleGraph.piBoxProd G`
from factor edge-colourings `C : ∀ i, (G i).EdgeLabeling K`. -/
noncomputable def piBoxProdEdgeLabeling {ι K : Type*} {V : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} (C : ∀ i, (G i).EdgeLabeling K) :
    (piBoxProd G).EdgeLabeling K :=
  EdgeLabeling.mk
    (fun x y h ↦ (C (piBoxProd_adj.mp h).choose).get
      (x (piBoxProd_adj.mp h).choose) (y (piBoxProd_adj.mp h).choose)
      (piBoxProd_adj.mp h).choose_spec.1)
    (fun x y h ↦ by
      have hi : (piBoxProd_adj.mp h.symm).choose = (piBoxProd_adj.mp h).choose :=
        piBoxProdAdj_choose_eq h.symm (piBoxProd_adj.mp h).choose_spec.1.symm
      have hget : ∀ (k : ι) (hk : k = (piBoxProd_adj.mp h).choose)
          (h1 : (G k).Adj (y k) (x k))
          (h2 : (G (piBoxProd_adj.mp h).choose).Adj
            (x (piBoxProd_adj.mp h).choose) (y (piBoxProd_adj.mp h).choose)),
          (C k).get (y k) (x k) h1 =
            (C (piBoxProd_adj.mp h).choose).get
              (x (piBoxProd_adj.mp h).choose) (y (piBoxProd_adj.mp h).choose) h2 := by
        rintro _ rfl h1 _; exact (C _).get_comm _ _ h1
      exact hget _ hi _ _)

/-- Evaluation of `piBoxProdEdgeLabeling` on an edge changing coordinate `i`. -/
theorem piBoxProdEdgeLabeling_get {ι K : Type*} {V : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} (C : ∀ i, (G i).EdgeLabeling K)
    {x y : ∀ i, V i} {i : ι} (hadj : (G i).Adj (x i) (y i))
    (heq : ∀ j, j ≠ i → x j = y j) :
    (piBoxProdEdgeLabeling C).get x y (piBoxProd_adj.mpr ⟨i, hadj, heq⟩) =
      (C i).get (x i) (y i) hadj := by
  let hadj' : (piBoxProd G).Adj x y := piBoxProd_adj.mpr ⟨i, hadj, heq⟩
  have hi : (piBoxProd_adj.mp hadj').choose = i := piBoxProdAdj_choose_eq hadj' hadj
  change (C (piBoxProd_adj.mp hadj').choose).get
    (x (piBoxProd_adj.mp hadj').choose) (y (piBoxProd_adj.mp hadj').choose)
    (piBoxProd_adj.mp hadj').choose_spec.1 = (C i).get (x i) (y i) hadj
  generalize (piBoxProd_adj.mp hadj').choose = k,
    (piBoxProd_adj.mp hadj').choose_spec.1 = hk at hi ⊢
  subst hi; rfl

/-- Each colour class of `piBoxProdEdgeLabeling C` is the indexed Cartesian product of the
corresponding colour classes `(C i).labelGraph c`. -/
theorem labelGraph_piBoxProdEdgeLabeling {ι K : Type*} {V : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} (C : ∀ i, (G i).EdgeLabeling K) (c : K) :
    (piBoxProdEdgeLabeling C).labelGraph c = piBoxProd fun i ↦ (C i).labelGraph c := by
  ext x y
  simp only [EdgeLabeling.labelGraph_adj, ← EdgeLabeling.get_eq, piBoxProd_adj]
  constructor
  · rintro ⟨h, hc⟩; rcases h with ⟨i, hadj, heq⟩
    exact ⟨i, ⟨hadj, (piBoxProdEdgeLabeling_get C hadj heq).symm.trans hc⟩, heq⟩
  · rintro ⟨i, ⟨hadj, hc⟩, heq⟩
    exact ⟨piBoxProd_adj.mpr ⟨i, hadj, heq⟩, (piBoxProdEdgeLabeling_get C hadj heq).trans hc⟩

end PiInheritedColoring

section CPColourLemma

variable {V W K : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private noncomputable def constLabeling (G : SimpleGraph V) (j : K) : G.EdgeLabeling K :=
  EdgeLabeling.mk (fun _ _ _ ↦ j) fun _ _ _ ↦ rfl

private lemma constLabeling_labelGraph_self (G : SimpleGraph V) (j : K) :
    (constLabeling G j).labelGraph j = G := by
  ext x y; simp only [constLabeling, EdgeLabeling.labelGraph_adj]
  exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, rfl⟩⟩

private lemma constLabeling_labelGraph_of_ne (G : SimpleGraph V) {j c : K} (hjc : j ≠ c) :
    (constLabeling G j).labelGraph c = ⊥ := by
  ext x y; simp only [constLabeling, EdgeLabeling.labelGraph_adj, bot_adj]
  exact ⟨fun ⟨_, h⟩ ↦ absurd h hjc, False.elim⟩

private lemma colorDeg_def {G : SimpleGraph V} (C : G.EdgeLabeling K) (j : K) (v : V) :
    colorDeg C j v = ((C.labelGraph j).neighborSet v).ncard := rfl

private lemma colorClosedNeighEdges_def [Fintype V] {G : SimpleGraph V}
    (C : G.EdgeLabeling K) (j : K) (v : V) :
    colorClosedNeighEdges C j v =
      (by classical
        exact #((C.labelGraph j).edgeFinset.filter fun e ↦ ∀ w ∈ e, w = v ∨ G.Adj v w)) := by
  classical
  convert colorClosedNeighEdges_eq_card_filter C j v

private lemma openNeighEdgeCount_def [Fintype V] (G : SimpleGraph V) (v : V) :
    openNeighEdgeCount G v =
      (by classical
        exact #(G.edgeFinset.filter fun e ↦ ∀ w ∈ e, G.Adj v w)) := by
  classical
  convert openNeighEdgeCount_eq_card_filter G v

private lemma colorClosedNeighEdges_const_of_ne [Fintype V] (G : SimpleGraph V)
    {j c : K} (hjc : j ≠ c) (v : V) :
    colorClosedNeighEdges (constLabeling G j) c v = 0 := by
  classical
  rw [colorClosedNeighEdges_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he _; rw [mem_edgeFinset, constLabeling_labelGraph_of_ne G hjc] at he
  exact absurd he (by simp)

/-- Lemma 2.2 (`CPColourLemma`, colour degree): `deg_j(u, v) = deg_j^G(u) + deg_j^H(v)` in
`G □ H`. -/
theorem colorDeg_boxProd [Finite V] [Finite W] (CG : G.EdgeLabeling K) (CH : H.EdgeLabeling K)
    (j : K) (u : V) (v : W) :
    colorDeg (boxProdEdgeLabeling CG CH) j (u, v) = colorDeg CG j u + colorDeg CH j v := by
  classical
  have := Fintype.ofFinite V; have := Fintype.ofFinite W
  simp only [colorDeg_def, labelGraph_boxProdEdgeLabeling]
  rw [ncard_neighborSet, ncard_neighborSet, ncard_neighborSet, degree_boxProd]

/-- Lemma 2.2 (`CPColourLemma`, closed neighbourhood colour edge count):
`e_j[u, v] = e_j^G[u] + e_j^H[v]` in `G □ H`. -/
theorem colorClosedNeighEdges_boxProd [Fintype V] [Fintype W]
    (CG : G.EdgeLabeling K) (CH : H.EdgeLabeling K) (j : K) (u : V) (v : W) :
    colorClosedNeighEdges (boxProdEdgeLabeling CG CH) j (u, v) =
      colorClosedNeighEdges CG j u + colorClosedNeighEdges CH j v := by
  classical
  rw [colorClosedNeighEdges_def, colorClosedNeighEdges_def, colorClosedNeighEdges_def]
  let LG := CG.labelGraph j; let LH := CH.labelGraph j
  have hL : (boxProdEdgeLabeling CG CH).labelGraph j = LG □ LH :=
    labelGraph_boxProdEdgeLabeling CG CH j
  let SL := ((boxProdEdgeLabeling CG CH).labelGraph j).edgeFinset.filter fun e ↦
    ∀ w ∈ e, w = (u, v) ∨ (G □ H).Adj (u, v) w
  let SG := LG.edgeFinset.filter fun e ↦ ∀ x ∈ e, x = u ∨ G.Adj u x
  let SH := LH.edgeFinset.filter fun e ↦ ∀ y ∈ e, y = v ∨ H.Adj v y
  let fG : Sym2 V → Sym2 (V × W) := Sym2.map fun x ↦ (x, v)
  let fH : Sym2 W → Sym2 (V × W) := Sym2.map fun y ↦ (u, y)
  have hG_end : ∀ {x : V} {y : W}, (x, y) = (u, v) ∨ (G □ H).Adj (u, v) (x, y) →
      x = u ∨ G.Adj u x := by
    rintro x y (h | h); · exact Or.inl (Prod.mk.inj h).1
    · rcases boxProd_adj.mp h with ⟨hux, _⟩ | ⟨_, hux⟩; · exact Or.inr hux
      · exact Or.inl hux.symm
  have hH_end : ∀ {x : V} {y : W}, (x, y) = (u, v) ∨ (G □ H).Adj (u, v) (x, y) →
      y = v ∨ H.Adj v y := by
    rintro x y (h | h); · exact Or.inl (Prod.mk.inj h).2
    · rcases boxProd_adj.mp h with ⟨_, hvy⟩ | ⟨hvy, _⟩; · exact Or.inl hvy.symm
      · exact Or.inr hvy
  have hpart : SL = SG.image fG ∪ SH.image fH := by
    ext e
    simp only [SL, SG, SH, fG, fH, mem_filter, mem_edgeFinset, mem_union, mem_image, hL]
    constructor
    · induction e using Sym2.inductionOn with
      | hf p₁ p₂ =>
        rcases p₁ with ⟨x₁, y₁⟩; rcases p₂ with ⟨x₂, y₂⟩
        simp only [SimpleGraph.mem_edgeSet, Sym2.mem_iff, forall_eq_or_imp, forall_eq]
        rintro ⟨hadj, h1, h2⟩
        rcases boxProd_adj.mp hadj with ⟨hadjG, hy⟩ | ⟨hadjH, hx⟩
        · change y₁ = y₂ at hy; subst hy
          have hy₁ : y₁ = v := by
            rcases h1 with h1 | h1; · exact (Prod.mk.inj h1).2
            · rcases boxProd_adj.mp h1 with ⟨_, hvy⟩ | ⟨_, hux₁⟩; · exact hvy.symm
              · rcases h2 with h2 | h2; · exact (Prod.mk.inj h2).2
                · rcases boxProd_adj.mp h2 with ⟨_, hvy⟩ | ⟨_, hux₂⟩; · exact hvy.symm
                  · exact absurd (hux₁.symm.trans hux₂) hadjG.ne
          cases hy₁; left
          refine ⟨s(x₁, x₂), ⟨hadjG, fun x hx ↦ ?_⟩, Sym2.map_mk (fun x ↦ (x, v)) x₁ x₂⟩
          rcases Sym2.mem_iff.mp hx with rfl | rfl; · exact hG_end h1
          · exact hG_end h2
        · change x₁ = x₂ at hx; subst hx
          have hx₁ : x₁ = u := by
            rcases h1 with h1 | h1; · exact (Prod.mk.inj h1).1
            · rcases boxProd_adj.mp h1 with ⟨_, hvy₁⟩ | ⟨_, hux⟩
              · rcases h2 with h2 | h2; · exact (Prod.mk.inj h2).1
                · rcases boxProd_adj.mp h2 with ⟨_, hvy₂⟩ | ⟨_, hux⟩
                  · exact absurd (hvy₁.symm.trans hvy₂) hadjH.ne
                  · exact hux.symm
              · exact hux.symm
          cases hx₁; right
          refine ⟨s(y₁, y₂), ⟨hadjH, fun y hy ↦ ?_⟩, Sym2.map_mk (fun y ↦ (u, y)) y₁ y₂⟩
          rcases Sym2.mem_iff.mp hy with rfl | rfl; · exact hH_end h1
          · exact hH_end h2
    · rintro (⟨e', ⟨hadjG, hx⟩, rfl⟩ | ⟨e', ⟨hadjH, hy⟩, rfl⟩)
      · induction e' using Sym2.inductionOn with
        | hf a b =>
          simp only [SimpleGraph.mem_edgeSet, Sym2.map_mk, Sym2.mem_iff,
            forall_eq_or_imp, forall_eq] at hx ⊢
          exact ⟨boxProd_adj_left.mpr hadjG,
            hx.1.elim (fun h ↦ Or.inl (by rw [h])) fun h ↦ Or.inr (boxProd_adj_left.mpr h),
            hx.2.elim (fun h ↦ Or.inl (by rw [h])) fun h ↦ Or.inr (boxProd_adj_left.mpr h)⟩
      · induction e' using Sym2.inductionOn with
        | hf a b =>
          simp only [SimpleGraph.mem_edgeSet, Sym2.map_mk, Sym2.mem_iff,
            forall_eq_or_imp, forall_eq] at hy ⊢
          exact ⟨boxProd_adj_right.mpr hadjH,
            hy.1.elim (fun h ↦ Or.inl (by rw [h])) fun h ↦ Or.inr (boxProd_adj_right.mpr h),
            hy.2.elim (fun h ↦ Or.inl (by rw [h])) fun h ↦ Or.inr (boxProd_adj_right.mpr h)⟩
  have hdisj : Disjoint (SG.image fG) (SH.image fH) := by
    rw [Finset.disjoint_left]; intro e he₁ he₂
    simp only [SG, SH, fG, fH, mem_image, mem_filter, mem_edgeFinset] at he₁ he₂
    rcases he₁ with ⟨e₁, ⟨he₁_adj, _⟩, rfl⟩; rcases he₂ with ⟨e₂, _, heq⟩
    induction e₁ using Sym2.inductionOn with
    | hf x₁ x₂ =>
      induction e₂ using Sym2.inductionOn with
      | hf y₁ y₂ =>
        simp only [SimpleGraph.mem_edgeSet] at he₁_adj
        simp only [Sym2.map_mk, Sym2.eq_iff, Prod.mk.injEq] at heq
        rcases heq with ⟨⟨rfl, _⟩, rfl, _⟩ | ⟨⟨rfl, _⟩, rfl, _⟩ <;> exact LG.irrefl he₁_adj
  have hinjG : Set.InjOn fG SG :=
    fun _ _ _ _ h ↦ Sym2.map.injective (fun _ _ hxy ↦ (Prod.mk.inj hxy).1) h
  have hinjH : Set.InjOn fH SH :=
    fun _ _ _ _ h ↦ Sym2.map.injective (fun _ _ hxy ↦ (Prod.mk.inj hxy).2) h
  convert (congr_arg Finset.card hpart).trans
    ((Finset.card_union_of_disjoint hdisj).trans
      (congrArg₂ (· + ·) (Finset.card_image_of_injOn hinjG) (Finset.card_image_of_injOn hinjH)))

/-- Closed-neighbourhood edge count `e_{G □ H}[u, v] = e_G[u] + e_H[v]`. -/
theorem closedNeighEdgeCount_boxProd [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (u : V) (v : W) :
    closedNeighEdgeCount (G □ H) (u, v) =
      closedNeighEdgeCount G u + closedNeighEdgeCount H v := by
  have h := colorClosedNeighEdges_boxProd (constLabeling G ()) (constLabeling H ()) () u v
  have hconst : boxProdEdgeLabeling (constLabeling G ()) (constLabeling H ()) =
      constLabeling (G □ H) () := by ext x y _
  rw [hconst] at h; simpa only [constLabeling, colorClosedNeighEdges_const] using h

/-- Open-neighbourhood edge count `e_{G □ H}(u, v) = e_G(u) + e_H(v)`. -/
theorem openNeighEdgeCount_boxProd [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (u : V) (v : W) :
    openNeighEdgeCount (G □ H) (u, v) =
      openNeighEdgeCount G u + openNeighEdgeCount H v := by
  classical
  have hcl := closedNeighEdgeCount_boxProd G H u v
  have h1 := closedNeighEdgeCount_eq_open_add_degree (G □ H) (u, v)
  have h2 := closedNeighEdgeCount_eq_open_add_degree G u
  have h3 := closedNeighEdgeCount_eq_open_add_degree H v
  simp only [degree_boxProd] at h1; omega

/-- Canonical equivalence between `Σ i, (G i).neighborSet (x i)` and
`(piBoxProd G).neighborSet x`. -/
noncomputable def neighborSetPiBoxProdEquiv {ι : Type*} [DecidableEq ι]
    {V : ι → Type*} (G : ∀ i, SimpleGraph (V i)) (x : ∀ i, V i) :
    (Σ i : ι, (G i).neighborSet (x i)) ≃ (piBoxProd G).neighborSet x where
  toFun := fun ⟨i, ⟨v, hv⟩⟩ ↦
    ⟨Function.update x i v, piBoxProd_adj.mpr ⟨i, by simpa using hv, fun j hj ↦ by simp [hj]⟩⟩
  invFun := fun ⟨y, hy⟩ ↦
    let hex := piBoxProd_adj.mp hy
    ⟨hex.choose, ⟨y hex.choose, hex.choose_spec.1⟩⟩
  left_inv := by
    rintro ⟨i, ⟨v, hv⟩⟩
    have hex : ∃ k, (G k).Adj (x k) (Function.update x i v k) ∧
        ∀ j, j ≠ k → x j = Function.update x i v j :=
      ⟨i, by simpa using hv, fun j hj ↦ by simp [hj]⟩
    have hch : hex.choose = i := by
      by_contra hne; have heq := hex.choose_spec.1.ne; simp [hne] at heq
    have hsigma : ∀ (k : ι) (hk : k = i) (h1 : (G k).Adj (x k) (Function.update x i v k)),
        (⟨k, ⟨Function.update x i v k, h1⟩⟩ : Σ j : ι, (G j).neighborSet (x j)) =
        ⟨i, ⟨v, hv⟩⟩ := by rintro _ rfl _; simp
    exact hsigma hex.choose hch hex.choose_spec.1
  right_inv := by
    rintro ⟨y, hy⟩; apply Subtype.ext; funext j
    have hex := piBoxProd_adj.mp hy
    by_cases hj : j = hex.choose; · subst hj; simp
    · simp [hj, hex.choose_spec.2 j hj]

@[simp]
lemma neighborSetPiBoxProdEquiv_apply {ι : Type*} [DecidableEq ι] {V : ι → Type*}
    (G : ∀ i, SimpleGraph (V i)) (x : ∀ i, V i) (p : Σ i, (G i).neighborSet (x i)) :
    (neighborSetPiBoxProdEquiv G x p : ∀ i, V i) = Function.update x p.1 p.2 := rfl

private lemma ncard_neighborSet_piBoxProd {ι : Type*} [Fintype ι]
    {V : ι → Type*} [∀ i, Finite (V i)] (G : ∀ i, SimpleGraph (V i)) (x : ∀ i, V i) :
    ((piBoxProd G).neighborSet x).ncard = ∑ i : ι, ((G i).neighborSet (x i)).ncard := by
  classical
  have heq : Nat.card (Σ i : ι, (G i).neighborSet (x i)) =
      Nat.card ((piBoxProd G).neighborSet x) := Nat.card_congr (neighborSetPiBoxProdEquiv G x)
  rw [← Nat.card_coe_set_eq, ← heq, Nat.card_sigma]
  exact Finset.sum_congr rfl fun i _ ↦ Nat.card_coe_set_eq _

/-- Lemma 2.2 (`CPColourLemma`, `q`-factor colour degree):
`deg_c(x) = ∑ i, deg_c^{G_i}(x_i)` in `piBoxProd G`. -/
theorem colorDeg_piBoxProd {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, Finite (V i)]
    {G : ∀ i, SimpleGraph (V i)} (C : ∀ i, (G i).EdgeLabeling K) (c : K) (x : ∀ i, V i) :
    colorDeg (piBoxProdEdgeLabeling C) c x = ∑ i : ι, colorDeg (C i) c (x i) := by
  simp only [colorDeg_def, labelGraph_piBoxProdEdgeLabeling]
  exact ncard_neighborSet_piBoxProd (fun i ↦ (C i).labelGraph c) x

/-- Lemma 2.2 (`CPColourLemma`, `q`-factor closed neighbourhood colour edge count):
`e_c[x] = ∑ i, e_c^{G_i}[x_i]` in `piBoxProd G`. -/
theorem colorClosedNeighEdges_piBoxProd {ι : Type*} [DecidableEq ι] [Fintype ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] {G : ∀ i, SimpleGraph (V i)}
    (C : ∀ i, (G i).EdgeLabeling K) (c : K) (x : ∀ i, V i) :
    colorClosedNeighEdges (piBoxProdEdgeLabeling C) c x =
      ∑ i : ι, colorClosedNeighEdges (C i) c (x i) := by
  classical
  simp only [colorClosedNeighEdges_def]
  have hL : (piBoxProdEdgeLabeling C).labelGraph c = piBoxProd fun i ↦ (C i).labelGraph c :=
    labelGraph_piBoxProdEdgeLabeling C c
  let SL := ((piBoxProdEdgeLabeling C).labelGraph c).edgeFinset.filter fun e ↦
    ∀ w ∈ e, w = x ∨ (piBoxProd G).Adj x w
  let Si : ι → Finset (Sym2 (∀ i, V i)) := fun i ↦
    (((C i).labelGraph c).edgeFinset.filter fun e ↦ ∀ u ∈ e, u = x i ∨ (G i).Adj (x i) u).image
      (Sym2.map (Function.update x i))
  have hpart : SL = Finset.univ.biUnion Si := by
    ext e
    simp only [SL, Si, mem_filter, mem_edgeFinset, mem_biUnion, mem_univ, true_and, mem_image, hL]
    constructor
    · induction e using Sym2.inductionOn with
      | hf y z =>
        simp only [SimpleGraph.mem_edgeSet, piBoxProd_adj, Sym2.mem_iff,
          forall_eq_or_imp, forall_eq]
        rintro ⟨⟨i, hadj, heq⟩, hy, hz⟩
        have hy_rest : ∀ j, j ≠ i → y j = x j := by
          intro j₀ hj₀; by_contra hne₀
          rcases hy with rfl | ⟨k, hk, hkx⟩; · exact hne₀ rfl
          have hkj : k = j₀ := by by_contra h; exact hne₀ (hkx j₀ (Ne.symm h)).symm
          subst hkj
          have hyi : y i = x i := (hkx i (Ne.symm hj₀)).symm
          have hzk : z k ≠ x k := (heq k hj₀).symm ▸ hk.ne.symm
          rcases hz with rfl | ⟨k', _, hk'x⟩; · exact hzk rfl
          have hk'k : k' = k := by by_contra h; exact hzk (hk'x k (Ne.symm h)).symm
          subst hk'k; exact hadj.ne (hyi.trans (hk'x i (Ne.symm hj₀)))
        have hz_rest : ∀ j, j ≠ i → z j = x j := fun j hj ↦ (heq j hj).symm.trans (hy_rest j hj)
        have hcoord : ∀ w : ∀ i, V i,
            w = x ∨ (∃ k, (G k).Adj (x k) (w k) ∧ ∀ j, j ≠ k → x j = w j) →
            w i = x i ∨ (G i).Adj (x i) (w i) := by
          rintro w (rfl | ⟨k, hk, hkx⟩); · exact Or.inl rfl
          · by_cases hki : k = i; · subst hki; exact Or.inr hk
            · exact Or.inl (hkx i (Ne.symm hki)).symm
        have hupd : ∀ w : ∀ i, V i, (∀ j, j ≠ i → w j = x j) → Function.update x i (w i) = w := by
          intro w hw; funext j; by_cases hji : j = i; · subst hji; simp
          · simp [hji, hw j hji]
        refine ⟨i, s(y i, z i), ⟨hadj, fun u hu ↦ ?_⟩, ?_⟩
        · rcases Sym2.mem_iff.mp hu with rfl | rfl; · exact hcoord y hy
          · exact hcoord z hz
        · simp [hupd y hy_rest, hupd z hz_rest]
    · rintro ⟨i, e', ⟨hadj, hu⟩, rfl⟩
      induction e' using Sym2.inductionOn with
      | hf a b =>
        simp only [SimpleGraph.mem_edgeSet, piBoxProd_adj, Sym2.map_mk, Sym2.mem_iff,
          forall_eq_or_imp, forall_eq] at hu ⊢
        have hpt : ∀ u : V i, u = x i ∨ (G i).Adj (x i) u →
            Function.update x i u = x ∨
              ∃ k, (G k).Adj (x k) (Function.update x i u k) ∧
                ∀ j, j ≠ k → x j = Function.update x i u j := by
          rintro u (rfl | hxa); · exact Or.inl (Function.update_eq_self i x)
          · exact Or.inr ⟨i, by simpa using hxa, fun j hj ↦ by simp [hj]⟩
        exact ⟨⟨i, by simpa using hadj, fun j hj ↦ by simp [hj]⟩, hpt a hu.1, hpt b hu.2⟩
  have hdisj : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint Si := by
    intro i₁ _ i₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro e he₁ he₂
    simp only [Si, mem_image, mem_filter, mem_edgeFinset] at he₁ he₂
    rcases he₁ with ⟨e₁, ⟨hadj₁, _⟩, rfl⟩; rcases he₂ with ⟨e₂, _, heq⟩
    induction e₁ using Sym2.inductionOn with
    | hf a₁ b₁ =>
      induction e₂ using Sym2.inductionOn with
      | hf a₂ b₂ =>
        simp only [SimpleGraph.mem_edgeSet] at hadj₁
        simp only [Sym2.map_mk, Sym2.eq_iff] at heq
        rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
          · have ha' := congrFun ha i₁; have hb' := congrFun hb i₁
            simp only [Function.update_self, Function.update_of_ne hne] at ha' hb'
            simp_all [hadj₁.ne]
  have hinj : ∀ i ∈ (Finset.univ : Finset ι),
      Set.InjOn (Sym2.map (Function.update x i))
        (((C i).labelGraph c).edgeFinset.filter fun e ↦ ∀ u ∈ e, u = x i ∨ (G i).Adj (x i) u) :=
    fun i _ _ _ _ _ h ↦ Sym2.map.injective (Function.update_injective x i) h
  convert (congr_arg Finset.card hpart).trans
    ((Finset.card_biUnion hdisj).trans
      (Finset.sum_congr rfl fun i hi ↦ Finset.card_image_of_injOn (hinj i hi)))

/-- Indexed closed-neighbourhood edge count `e_{piBoxProd G}[x] = ∑ i, e_{G_i}[x_i]`. -/
theorem closedNeighEdgeCount_piBoxProd {ι : Type*} [DecidableEq ι] [Fintype ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] (G : ∀ i, SimpleGraph (V i)) (x : ∀ i, V i) :
    closedNeighEdgeCount (piBoxProd G) x = ∑ i : ι, closedNeighEdgeCount (G i) (x i) := by
  have h := colorClosedNeighEdges_piBoxProd (fun i ↦ constLabeling (G i) ()) () x
  have hconst : piBoxProdEdgeLabeling (fun i ↦ constLabeling (G i) ()) =
      constLabeling (piBoxProd G) () := by ext y z _
  rw [hconst] at h; simpa only [constLabeling, colorClosedNeighEdges_const] using h

end CPColourLemma

section CCPLemmas

/-- **Lemma 2.3 (CCP Lemma I)**: Given `k ≥ 2` and nonempty finite `a_i`-regular graphs `H_i`
(`0 < a_0 < a_1 < ... < a_{k-1}`) such that `max_u e_{H_{i+1}}[u] < min_v e_{H_i}[v]` for all
adjacent indices, the coloured Cartesian product `piBoxProd H` is an `a`-flip graph. -/
theorem ccpl1 {k : ℕ} (hk : 2 ≤ k) {V : Fin k → Type*} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
    (H : ∀ i, SimpleGraph (V i)) (a : Fin k → ℕ) (hmono : StrictMono a) (hpos : ∀ i, 0 < a i)
    (hreg : ∀ (i : Fin k) (v : V i), ((H i).neighborSet v).ncard = a i)
    (hclosed : ∀ (i : Fin (k - 1)) (u : V ⟨i.val + 1, by omega⟩) (v : V ⟨i.val, by omega⟩),
      closedNeighEdgeCount (H ⟨i.val + 1, by omega⟩) u <
        closedNeighEdgeCount (H ⟨i.val, by omega⟩) v) :
    IsSeqFlipGraph a (piBoxProd H) := by
  have hclosed_all : ∀ {i j : Fin k}, i < j → ∀ (u : V j) (v : V i),
      closedNeighEdgeCount (H j) u < closedNeighEdgeCount (H i) v := by
    intro i j hij; obtain ⟨m, hm⟩ := i; obtain ⟨n, hn⟩ := j; change m < n at hij
    induction n with
    | zero => omega
    | succ n ih =>
      intro u v; by_cases hmn : m = n; · subst hmn; exact hclosed ⟨m, by omega⟩ u v
      · obtain ⟨w⟩ := ‹∀ i, Nonempty (V i)› ⟨n, by omega⟩
        exact (hclosed ⟨n, by omega⟩ u w).trans (ih (by omega) (by omega) w v)
  let C := piBoxProdEdgeLabeling fun j : Fin k ↦ constLabeling (H j) j
  refine ⟨C, hk, inferInstance, hmono, hpos, fun w c ↦ ?_, fun w {i j} hij ↦ ?_⟩
  · rw [colorDeg_piBoxProd, Finset.sum_eq_single c]
    · simp only [colorDeg_def, constLabeling_labelGraph_self]; exact hreg c (w c)
    · intro b _ hbc; simp [colorDeg_def, constLabeling_labelGraph_of_ne (H b) hbc]
    · intro hc; exact absurd (Finset.mem_univ c) hc
  · rw [colorClosedNeighEdges_piBoxProd, colorClosedNeighEdges_piBoxProd]
    have hterm : ∀ (c : Fin k),
        ∑ m : Fin k, colorClosedNeighEdges (constLabeling (H m) m) c (w m) =
          closedNeighEdgeCount (H c) (w c) := by
      intro c; rw [Finset.sum_eq_single c]
      · exact colorClosedNeighEdges_const (H c) c (w c)
      · intro m _ hmc; exact colorClosedNeighEdges_const_of_ne (H m) hmc (w m)
      · intro hc; exact absurd (Finset.mem_univ c) hc
    rw [hterm j, hterm i]; exact hclosed_all hij (w j) (w i)

/-- **Lemma 2.4(i) (CCP Lemma II, part (i))**: For `q ≥ 1` and `k ≥ 2`, the coordinatewise sum
of `q` `k`-flip sequences is again a `k`-flip sequence. -/
theorem ccpl2_i {k q : ℕ} (hq : 1 ≤ q) (a : Fin q → Fin k → ℕ)
    (ha : ∀ j : Fin q, IsFlipSequence (a j)) :
    IsFlipSequence (fun i : Fin k ↦ ∑ j : Fin q, a j i) := by
  have hne_q : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  choose n G C hC using ha
  have hk : 2 ≤ k := (hC ⟨0, hq⟩).1
  have hne_vert : ∀ j : Fin q, Nonempty (Fin (n j)) := fun j ↦ (hC j).2.1
  have hseq : IsSeqFlipGraph (fun i : Fin k ↦ ∑ j : Fin q, a j i) (piBoxProd G) := by
    refine ⟨piBoxProdEdgeLabeling C, hk, inferInstance, ?_, ?_, ?_, ?_⟩
    · intro i₁ i₂ hi
      exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ (hC j).2.2.1 hi
    · intro i; exact Finset.sum_pos (fun j _ ↦ (hC j).2.2.2.1 i) Finset.univ_nonempty
    · intro x i; rw [colorDeg_piBoxProd]
      exact Finset.sum_congr rfl fun j _ ↦ (hC j).2.2.2.2.1 (x j) i
    · intro x i₁ i₂ hi
      rw [colorClosedNeighEdges_piBoxProd, colorClosedNeighEdges_piBoxProd]
      exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦
        (hC j).2.2.2.2.2 (x j) hi
  exact hseq.isFlipSequence

/-- **Lemma 2.4(ii) (CCP Lemma II, part (ii))**: If `H_j` (`1 ≤ j ≤ q`) are `(r_j, c_j)`-constant
graphs, then their Cartesian product is `(∑ r_j, ∑ c_j)`-constant. -/
theorem ccpl2_ii {ι : Type*} [DecidableEq ι] [Fintype ι] {V : ι → Type*} [∀ j, Fintype (V j)]
    {H : ∀ j, SimpleGraph (V j)} {r c : ι → ℕ}
    (hH : ∀ j, IsRCConstant (H j) (r j) (c j)) :
    IsRCConstant (piBoxProd H) (∑ j, r j) (∑ j, c j) := by
  classical
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [ncard_neighborSet_piBoxProd]; exact Finset.sum_congr rfl fun j _ ↦ (hH j).1 (x j)
  · have hcl := closedNeighEdgeCount_piBoxProd H x
    rw [closedNeighEdgeCount_eq_open_add_degree, ← (piBoxProd H).ncard_neighborSet x,
      ncard_neighborSet_piBoxProd] at hcl
    have hdeg : ∑ j, ((H j).neighborSet (x j)).ncard = ∑ j, r j :=
      Finset.sum_congr rfl fun j _ ↦ (hH j).1 (x j)
    have hrhs : ∑ j, closedNeighEdgeCount (H j) (x j) = (∑ j, r j) + (∑ j, c j) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ (hH j).closedNeighEdgeCount_eq (x j)
    rw [hdeg, hrhs] at hcl; omega

/-- Disjoint union of an indexed family of graphs `H : ∀ j, SimpleGraph (W j)` on `Σ j, W j`. -/
def sigmaGraph {ι : Type*} {W : ι → Type*} (H : ∀ j, SimpleGraph (W j)) :
    SimpleGraph (Σ j, W j) where
  Adj u v := ∃ (j : ι) (a b : W j), u = ⟨j, a⟩ ∧ v = ⟨j, b⟩ ∧ (H j).Adj a b
  symm := ⟨fun _ _ ⟨j, a, b, h1, h2, hadj⟩ ↦ ⟨j, b, a, h2, h1, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨j, a, b, h1, h2, hadj⟩ ↦ by
    obtain ⟨_, hab⟩ := Sigma.mk.inj_iff.mp (h1.symm.trans h2)
    cases eq_of_heq hab; exact (H j).irrefl hadj⟩

/-- Adjacency characterization for `sigmaGraph` within a single fibre `j`. -/
@[simp]
theorem sigmaGraph_adj_mk {ι : Type*} {W : ι → Type*} (H : ∀ j, SimpleGraph (W j))
    (j : ι) (u₁ u₂ : W j) :
    (sigmaGraph H).Adj ⟨j, u₁⟩ ⟨j, u₂⟩ ↔ (H j).Adj u₁ u₂ := by
  constructor
  · rintro ⟨i, a, b, h1, h2, hadj⟩
    obtain ⟨rfl, rfl⟩ := Sigma.mk.inj_iff.mp h1
    obtain ⟨_, h2'⟩ := Sigma.mk.inj_iff.mp h2
    cases eq_of_heq h2'; exact hadj
  · intro hadj; exact ⟨j, u₁, u₂, rfl, rfl, hadj⟩

/-- Exact graph isomorphism identifying the open neighbourhood induced subgraph of `piBoxProd G`
at `x` with the disjoint union of the open neighbourhood induced subgraphs of the factors. -/
noncomputable def neighborSetPiBoxProdIso {ι : Type*} [DecidableEq ι] {V : ι → Type*}
    (G : ∀ i, SimpleGraph (V i)) (x : ∀ i, V i) :
    sigmaGraph (fun i : ι ↦ (G i).induce ((G i).neighborSet (x i))) ≃g
      (piBoxProd G).induce ((piBoxProd G).neighborSet x) where
  toEquiv := neighborSetPiBoxProdEquiv G x
  map_rel_iff' := by
    rintro ⟨j₁, ⟨u₁, hu₁⟩⟩ ⟨j₂, ⟨u₂, hu₂⟩⟩
    simp only [comap_adj, Function.Embedding.coe_subtype, neighborSetPiBoxProdEquiv_apply,
      piBoxProd_adj]
    constructor
    · rintro ⟨i, hadj, heq⟩
      have hi1 : i = j₁ := by
        by_contra hne; have h1 := heq j₁ (Ne.symm hne); simp only [Function.update_self] at h1
        by_cases h12 : j₁ = j₂
        · subst h12; simp only [Function.update_self] at h1
          exact hadj.ne (by rw [Function.update_of_ne hne, Function.update_of_ne hne])
        · rw [Function.update_of_ne h12] at h1; exact hu₁.ne' h1
      have hi2 : i = j₂ := by
        by_contra hne; have h2 := heq j₂ (Ne.symm hne); simp only [Function.update_self] at h2
        have hne' : j₁ ≠ j₂ := hi1 ▸ hne
        rw [Function.update_of_ne hne'.symm] at h2; exact hu₂.ne h2
      have hj12 : j₁ = j₂ := hi1.symm.trans hi2
      subst hj12 hi1; rw [sigmaGraph_adj_mk]; simpa using hadj
    · rintro ⟨i, ⟨a, ha⟩, ⟨b, hb⟩, h1, h2, hadj⟩
      obtain ⟨rfl, h1'⟩ := Sigma.mk.inj_iff.mp h1; cases h1'
      obtain ⟨hj2, h2'⟩ := Sigma.mk.inj_iff.mp h2; subst hj2; cases eq_of_heq h2'
      refine ⟨j₂, by simpa using hadj, fun m hm ↦ by simp [hm]⟩

/-- **Lemma 2.4(iv) (CCP Lemma II, part (iv))**: The Cartesian product of constant-link graphs
`G_j` with links `H_j` is a constant-link graph with link `sigmaGraph H` (`⨆_j H_j`). -/
theorem ccpl2_iv {ι : Type*} {V W : ι → Type*} {G : ∀ j, SimpleGraph (V j)}
    {H : ∀ j, SimpleGraph (W j)} (hG : ∀ j, IsConstantLink (G j) (H j)) :
    IsConstantLink (piBoxProd G) (sigmaGraph H) := by
  classical
  intro x
  let e : ∀ j : ι, (G j).induce ((G j).neighborSet (x j)) ≃g H j :=
    fun j ↦ Classical.choice (hG j (x j))
  let eSum : sigmaGraph (fun j : ι ↦ (G j).induce ((G j).neighborSet (x j))) ≃g sigmaGraph H :=
    { toEquiv := Equiv.sigmaCongrRight fun j ↦ (e j).toEquiv
      map_rel_iff' := by
        rintro ⟨j₁, u₁⟩ ⟨j₂, u₂⟩; simp only [Equiv.sigmaCongrRight_apply]
        constructor
        · rintro ⟨i, a, b, h1, h2, hadj⟩
          obtain ⟨hji, ha⟩ := Sigma.mk.inj_iff.mp h1; subst hji; cases eq_of_heq ha
          obtain ⟨hj2, hb⟩ := Sigma.mk.inj_iff.mp h2; subst hj2; cases eq_of_heq hb
          exact ⟨j₂, u₁, u₂, rfl, rfl, (e j₂).map_rel_iff.mp hadj⟩
        · rintro ⟨i, a, b, h1, h2, hadj⟩
          obtain ⟨hji, ha⟩ := Sigma.mk.inj_iff.mp h1; subst hji; cases eq_of_heq ha
          obtain ⟨hj2, hb⟩ := Sigma.mk.inj_iff.mp h2; subst hj2; cases eq_of_heq hb
          exact ⟨j₂, e j₂ u₁, e j₂ u₂, rfl, rfl, (e j₂).map_rel_iff.mpr hadj⟩ }
  exact ⟨(neighborSetPiBoxProdIso G x).symm.trans eSum⟩

/-- **Lemma 2.4(iii) (CCP Lemma II, part (iii))**: If `H_j` (`1 ≤ j ≤ q`) are `(r_j, b)`-regular
graphs, then their Cartesian product is `(∑ r_j, b)`-regular. -/
theorem ccpl2_iii {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ j, Finite (V j)]
    {H : ∀ j, SimpleGraph (V j)} {r : ι → ℕ} {b : ℕ}
    (hH : ∀ j, IsLocallyRegular (H j) (r j) b) :
    IsLocallyRegular (piBoxProd H) (∑ j, r j) b := by
  classical
  refine ⟨fun x ↦ ?_, fun x u ↦ ?_⟩
  · rw [ncard_neighborSet_piBoxProd]; exact Finset.sum_congr rfl fun j _ ↦ (hH j).1 (x j)
  · let iso := neighborSetPiBoxProdIso H x
    obtain ⟨⟨j, w⟩, rfl⟩ := iso.surjective u
    let S_fam := fun i ↦ (H i).induce ((H i).neighborSet (x i))
    let S := sigmaGraph S_fam
    have hbij : (S.neighborSet ⟨j, w⟩) ≃
        (((piBoxProd H).induce ((piBoxProd H).neighborSet x)).neighborSet (iso ⟨j, w⟩)) :=
      { toFun := fun ⟨z, hz⟩ ↦ ⟨iso z, iso.map_rel_iff.mpr hz⟩
        invFun := fun ⟨z, hz⟩ ↦ ⟨iso.symm z, by
          change S.Adj ⟨j, w⟩ (iso.symm z)
          rw [← iso.map_rel_iff, iso.apply_symm_apply]; exact hz⟩
        left_inv := fun ⟨_, _⟩ ↦ by simp
        right_inv := fun ⟨_, _⟩ ↦ by simp }
    have hbij2 : ((S_fam j).neighborSet w) ≃ (S.neighborSet ⟨j, w⟩) :=
      Equiv.ofBijective
        (fun ⟨z, hz⟩ ↦ ⟨⟨j, z⟩, (sigmaGraph_adj_mk S_fam j w z).mpr hz⟩)
        ⟨fun ⟨_, _⟩ ⟨_, _⟩ h ↦
            Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp (Subtype.mk.inj h)).2),
          by
            rintro ⟨⟨i, z⟩, k, a, b', h1, h2, hadj⟩
            obtain ⟨rfl, rfl⟩ := Sigma.mk.inj_iff.mp h1
            obtain ⟨rfl, h2'⟩ := Sigma.mk.inj_iff.mp h2; cases eq_of_heq h2'
            exact ⟨⟨z, hadj⟩, rfl⟩⟩
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr hbij, ← Nat.card_congr hbij2,
      Nat.card_coe_set_eq]
    exact (hH j).2 (x j) w

end CCPLemmas

section Applications

private lemma openNeighEdgeCount_eq_ncard_induce_edgeSet {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) :
    openNeighEdgeCount G v = (G.induce (G.neighborSet v)).edgeSet.ncard := by
  classical
  let Nv := G.induce (G.neighborSet v)
  have hedge : #Nv.edgeFinset = openNeighEdgeCount G v := by
    rw [openNeighEdgeCount_def]
    refine Finset.card_bij (fun e _ ↦ e.map Subtype.val) ?_ ?_ ?_
    · intro e he; simp only [mem_edgeFinset, mem_filter] at he ⊢
      induction e using Sym2.inductionOn with
      | hf a b => simp only [Sym2.map_mk, Sym2.mem_iff, forall_eq_or_imp, forall_eq] at he ⊢
                  exact ⟨he, a.2, b.2⟩
    · intro _ _ _ _ hmap; exact Sym2.map.injective Subtype.val_injective hmap
    · intro e he; simp only [mem_filter, mem_edgeFinset] at he ⊢
      induction e using Sym2.inductionOn with
      | hf a b => simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq] at he
                  exact ⟨s(⟨a, he.2.1⟩, ⟨b, he.2.2⟩), he.1, rfl⟩
  rw [← hedge, ← Set.ncard_coe_finset, coe_edgeFinset]

/-- Every `(r, b)`-regular finite graph is `(r, r * b / 2)`-constant (`section2.tex`, line 40). -/
theorem IsLocallyRegular.isRCConstant {V : Type*} [Fintype V] {G : SimpleGraph V} {r b : ℕ}
    (h : IsLocallyRegular G r b) : IsRCConstant G r (r * b / 2) := by
  classical
  refine ⟨h.1, fun v ↦ ?_⟩
  let Nv := G.induce (G.neighborSet v)
  have hsum := Nv.sum_degrees_eq_twice_card_edges
  have hdeg : ∀ u : G.neighborSet v, Nv.degree u = b := fun u ↦ by
    rw [← Nv.ncard_neighborSet u]; exact h.2 v u
  simp_rw [hdeg, Finset.sum_const, Finset.card_univ] at hsum
  have hcard : Fintype.card (G.neighborSet v) = r := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; exact h.1 v
  rw [hcard, smul_eq_mul, ← Set.ncard_coe_finset, coe_edgeFinset,
    ← openNeighEdgeCount_eq_ncard_induce_edgeSet] at hsum
  omega

/-- Every `r`-regular graph with constant link `L` (`|E(L)| = c`) is `(r, c)`-constant
(`section2.tex`, line 42). -/
theorem IsConstantLink.isRCConstant {V W : Type*} [Fintype V]
    {G : SimpleGraph V} {L : SimpleGraph W} {r c : ℕ}
    (hreg : ∀ v : V, (G.neighborSet v).ncard = r) (hlink : IsConstantLink G L)
    (hL : L.edgeSet.ncard = c) :
    IsRCConstant G r c := by
  refine ⟨hreg, fun v ↦ ?_⟩
  obtain ⟨e⟩ := hlink v
  let Nv := G.induce (G.neighborSet v)
  have hbij : Nv.edgeSet ≃ L.edgeSet :=
    { toFun := fun ⟨edge, hedge⟩ ↦ ⟨edge.map e, by
        induction edge using Sym2.inductionOn with | hf a b => exact e.map_rel_iff.mpr hedge⟩
      invFun := fun ⟨edge, hedge⟩ ↦ ⟨edge.map e.symm, by
        induction edge using Sym2.inductionOn with
        | hf a b => exact e.map_rel_iff.mp (by simpa using hedge)⟩
      left_inv := fun ⟨edge, _⟩ ↦ by induction edge using Sym2.inductionOn with | hf _ _ => simp
      right_inv := fun ⟨edge, _⟩ ↦ by induction edge using Sym2.inductionOn with | hf _ _ => simp }
  rw [openNeighEdgeCount_eq_ncard_induce_edgeSet, ← Nat.card_coe_set_eq,
    Nat.card_congr hbij, Nat.card_coe_set_eq, hL]

/-- **Section 2 application (line 89)**: If `G` is `(b, c)`-constant, `b < r < b + c`, and `F`
is a triangle-free `r`-regular graph, then `G □ F` is a `(b, r)`-flip graph. -/
theorem isSeqFlipGraph_boxProd_of_isRCConstant {V U : Type*} [Fintype V] [Nonempty V]
    [Fintype U] [Nonempty U] {G : SimpleGraph V} {F : SimpleGraph U} {b c r : ℕ}
    (hG : IsRCConstant G b c) (hbr : b < r) (hrc : r < b + c)
    (hFreg : ∀ u : U, (F.neighborSet u).ncard = r) (hFtf : F.CliqueFree 3) :
    IsSeqFlipGraph ![b, r] (G □ F) := by
  classical
  have hb_pos : 0 < b := by
    by_contra hb0; have hb_eq : b = 0 := by omega
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hempty : G.neighborSet v₀ = ∅ :=
      (Set.ncard_eq_zero (G.neighborSet v₀).toFinite).mp (hb_eq ▸ hG.1 v₀)
    have hop0 : openNeighEdgeCount G v₀ = 0 := by
      rw [openNeighEdgeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e _ hall; induction e using Sym2.inductionOn with
      | hf x y =>
        have hx : x ∈ G.neighborSet v₀ := hall x (Sym2.mem_mk_left x y)
        rw [hempty] at hx; exact hx
    have hc0 : c = 0 := (hG.2 v₀).symm.trans hop0; omega
  let C := boxProdEdgeLabeling (constLabeling G (0 : Fin 2)) (constLabeling F (1 : Fin 2))
  have hFopen : ∀ u : U, openNeighEdgeCount F u = 0 := by
    intro u; have hindep := F.isIndepSet_neighborSet_of_triangleFree hFtf u
    rw [openNeighEdgeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he hall; induction e using Sym2.inductionOn with
    | hf x y =>
      have hadj : F.Adj x y := mem_edgeFinset.mp he
      exact hindep (hall x (Sym2.mem_mk_left x y)) (hall y (Sym2.mem_mk_right x y)) hadj.ne hadj
  refine ⟨C, le_rfl, inferInstance, ?_, ?_, ?_, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  · intro j; fin_cases j; · exact hb_pos
    · dsimp; omega
  · rintro ⟨v, u⟩ j; rw [colorDeg_boxProd]; fin_cases j
    · simp [colorDeg_def, constLabeling_labelGraph_self,
        constLabeling_labelGraph_of_ne F (by decide : (1 : Fin 2) ≠ 0), hG.1 v]
    · simp [colorDeg_def, constLabeling_labelGraph_self,
        constLabeling_labelGraph_of_ne G (by decide : (0 : Fin 2) ≠ 1), hFreg u]
  · rintro ⟨v, u⟩ i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    change colorClosedNeighEdges C 1 (v, u) < colorClosedNeighEdges C 0 (v, u)
    rw [colorClosedNeighEdges_boxProd, colorClosedNeighEdges_boxProd,
      colorClosedNeighEdges_const_of_ne G (by decide : (0 : Fin 2) ≠ 1) v,
      colorClosedNeighEdges_const_of_ne F (by decide : (1 : Fin 2) ≠ 0) u,
      constLabeling, colorClosedNeighEdges_const, constLabeling, colorClosedNeighEdges_const,
      zero_add, add_zero, hG.closedNeighEdgeCount_eq v,
      closedNeighEdgeCount_eq_open_add_degree, hFopen u, ← F.ncard_neighborSet u, hFreg u,
      zero_add]
    exact hrc

/-- **Section 2 application (line 85)**: If `G` is `b`-regular with constant link `L` where
`L.edgeSet.ncard = c`, `b < r < b + c`, and `F` is a triangle-free `r`-regular graph, then
`G □ F` is a `(b, r)`-flip graph. -/
theorem isSeqFlipGraph_boxProd_of_isConstantLink {V W U : Type*} [Fintype V] [Nonempty V]
    [Fintype U] [Nonempty U]
    {G : SimpleGraph V} {L : SimpleGraph W} {F : SimpleGraph U} {b c r : ℕ}
    (hGreg : ∀ v : V, (G.neighborSet v).ncard = b) (hlink : IsConstantLink G L)
    (hL : L.edgeSet.ncard = c) (hbr : b < r) (hrc : r < b + c)
    (hFreg : ∀ u : U, (F.neighborSet u).ncard = r) (hFtf : F.CliqueFree 3) :
    IsSeqFlipGraph ![b, r] (G □ F) :=
  isSeqFlipGraph_boxProd_of_isRCConstant (hlink.isRCConstant hGreg hL) hbr hrc hFreg hFtf

/-- **Section 2 application (line 87)**: If `G` is `(b, c)`-regular, `b < r < b + b * c / 2`,
and `F` is a triangle-free `r`-regular graph, then `G □ F` is a `(b, r)`-flip graph. -/
theorem isSeqFlipGraph_boxProd_of_isLocallyRegular {V U : Type*} [Fintype V] [Nonempty V]
    [Fintype U] [Nonempty U] {G : SimpleGraph V} {F : SimpleGraph U} {b c r : ℕ}
    (hG : IsLocallyRegular G b c) (hbr : b < r) (hrc : r < b + b * c / 2)
    (hFreg : ∀ u : U, (F.neighborSet u).ncard = r) (hFtf : F.CliqueFree 3) :
    IsSeqFlipGraph ![b, r] (G □ F) :=
  isSeqFlipGraph_boxProd_of_isRCConstant hG.isRCConstant hbr hrc hFreg hFtf

end Applications

section CompleteBipartiteFactorization

/-- The balanced complete bipartite graph `K_{m, m}` on `Fin m ⊕ Fin m`. -/
abbrev completeBipartiteGraph (m : ℕ) : SimpleGraph (Fin m ⊕ Fin m) :=
  _root_.completeBipartiteGraph (Fin m) (Fin m)

/-- `K_{m, m}` is `m`-regular. -/
theorem completeBipartiteGraph_isRegularOfDegree (m : ℕ)
    [DecidableRel (completeBipartiteGraph m).Adj] :
    (completeBipartiteGraph m).IsRegularOfDegree m := by
  rintro (i | j)
  · have hns : (completeBipartiteGraph m).neighborFinset (.inl i) = Finset.univ.image Sum.inr := by
      ext (a | b) <;> simp [completeBipartiteGraph_adj]
    rw [← card_neighborFinset_eq_degree, hns,
      Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
  · have hns : (completeBipartiteGraph m).neighborFinset (.inr j) = Finset.univ.image Sum.inl := by
      ext (a | b) <;> simp [completeBipartiteGraph_adj]
    rw [← card_neighborFinset_eq_degree, hns,
      Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]

/-- Every vertex in `K_{m, m}` has neighbour-set `ncard` equal to `m`. -/
theorem completeBipartiteGraph_ncard_neighborSet (m : ℕ) (v : Fin m ⊕ Fin m) :
    ((completeBipartiteGraph m).neighborSet v).ncard = m := by
  classical
  rw [(completeBipartiteGraph m).ncard_neighborSet v]
  exact completeBipartiteGraph_isRegularOfDegree m v

/-- `K_{m, m}` is triangle-free (`CliqueFree 3`). -/
theorem completeBipartiteGraph_cliqueFree_three (m : ℕ) :
    (completeBipartiteGraph m).CliqueFree 3 := by
  intro s hs
  rcases Finset.card_eq_three.mp hs.2 with ⟨a, b, c, hab, hac, hbc, rfl⟩
  have h1 := hs.1 (by simp) (by simp) hab
  have h2 := hs.1 (by simp) (by simp) hac
  have h3 := hs.1 (by simp) (by simp) hbc
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;>
    simp [completeBipartiteGraph_adj] at h1 h2 h3

/-- The cyclic shift involution on `Fin m ⊕ Fin m` pairing `.inl i ↔ .inr ((i + s) mod m)`. -/
def bipartiteShiftPartner (m : ℕ) (s : Fin m) : (Fin m ⊕ Fin m) → (Fin m ⊕ Fin m)
  | .inl i => .inr ⟨(i.val + s.val) % m, Nat.mod_lt _ s.pos⟩
  | .inr j => .inl ⟨(j.val + (m - s.val)) % m, Nat.mod_lt _ s.pos⟩

/-- `bipartiteShiftPartner m s` is an involution on `Fin m ⊕ Fin m`. -/
@[simp]
theorem bipartiteShiftPartner_involutive (m : ℕ) (s : Fin m) :
    Function.Involutive (bipartiteShiftPartner m s) := by
  rintro (i | j)
  · simp only [bipartiteShiftPartner, Sum.inl.injEq, Fin.ext_iff]
    rw [Nat.mod_add_mod, add_assoc, Nat.add_sub_of_le (Nat.le_of_lt s.isLt),
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  · simp only [bipartiteShiftPartner, Sum.inr.injEq, Fin.ext_iff]
    rw [Nat.mod_add_mod, add_assoc, Nat.sub_add_cancel (Nat.le_of_lt s.isLt),
      Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

private lemma mod_eq_of_add_mod_eq {m a b c : ℕ} (ha : a < m) (hb : b < m) (hc : c < m)
    (h : (a + b) % m = (a + c) % m) : b = c := by
  have h1 : ((m - a) + (a + b)) % m = ((m - a) + (a + c)) % m := by
    rw [Nat.add_mod, h, ← Nat.add_mod]
  rwa [← add_assoc, Nat.sub_add_cancel (Nat.le_of_lt ha), Nat.add_mod_left,
    Nat.mod_eq_of_lt hb, ← add_assoc, Nat.sub_add_cancel (Nat.le_of_lt ha),
    Nat.add_mod_left, Nat.mod_eq_of_lt hc] at h1

private lemma mod_add_sub_add_cancel {m a b : ℕ} (ha : a < m) (hb : b < m) :
    (a + (m - (a + (m - b)) % m)) % m = b := by
  by_cases hlt : a + (m - b) < m
  · rw [Nat.mod_eq_of_lt hlt, show a + (m - (a + (m - b))) = b by omega, Nat.mod_eq_of_lt hb]
  · have hmod : (a + (m - b)) % m = a + (m - b) - m := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod, show a + (m - (a + (m - b) - m)) = m + b by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt hb]

private lemma bipartiteShiftPartner_inj {m : ℕ} {s₁ s₂ : Fin m} {u v : Fin m ⊕ Fin m}
    (h1 : bipartiteShiftPartner m s₁ u = v) (h2 : bipartiteShiftPartner m s₂ u = v) :
    s₁ = s₂ := by
  cases u with
  | inl i =>
    rw [← h2] at h1; simp only [bipartiteShiftPartner, Sum.inr.injEq, Fin.ext_iff] at h1
    exact Fin.ext (mod_eq_of_add_mod_eq i.isLt s₁.isLt s₂.isLt h1)
  | inr j =>
    rw [← h2] at h1; simp only [bipartiteShiftPartner, Sum.inl.injEq, Fin.ext_iff] at h1
    have h1' : (j.val + (m - s₁.val) % m) % m = (j.val + (m - s₂.val) % m) % m := by
      simpa [Nat.add_mod] using h1
    have hsub := mod_eq_of_add_mod_eq j.isLt (Nat.mod_lt _ j.pos) (Nat.mod_lt _ j.pos) h1'
    have hs1 := s₁.isLt; have hs2 := s₂.isLt
    by_cases hz₁ : s₁.val = 0 <;> by_cases hz₂ : s₂.val = 0
    · exact Fin.ext (by omega)
    · rw [hz₁, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hsub; omega
    · rw [hz₂, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hsub; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hsub
      exact Fin.ext (by omega)

/-- Each cyclic shift `s : Fin m` defines a `1`-factor involution of `K_{m, m}`. -/
theorem isOneFactor_completeBipartiteGraph (m : ℕ) (s : Fin m) :
    (completeBipartiteGraph m).IsOneFactor (bipartiteShiftPartner m s) := by
  refine ⟨bipartiteShiftPartner_involutive m s, ?_⟩
  rintro (i | j) <;> simp [bipartiteShiftPartner, completeBipartiteGraph_adj]

/-- The `s`-th cyclic `1`-factor spanning subgraph of `K_{m, m}`. -/
def bipartiteShiftFactor (m : ℕ) (s : Fin m) : SimpleGraph (Fin m ⊕ Fin m) :=
  (isOneFactor_completeBipartiteGraph m s).toSimpleGraph

/-- The cyclic shift factors partition `K_{m, m}` into `m` edge-disjoint `1`-factors. -/
theorem isKFactorization_completeBipartiteGraph (m : ℕ) :
    (completeBipartiteGraph m).IsKFactorization 1 (bipartiteShiftFactor m) := by
  refine ⟨fun s ↦ (isOneFactor_completeBipartiteGraph m s).isKFactor_toSimpleGraph, ?_, ?_⟩
  · intro s₁ s₂ hne; rw [SimpleGraph.disjoint_left]; intro u v h1 h2
    exact hne (bipartiteShiftPartner_inj h1 h2)
  · refine le_antisymm (iSup_le fun s ↦
      (isOneFactor_completeBipartiteGraph m s).isKFactor_toSimpleGraph.le) ?_
    rintro (i | j) (i' | j') hadj
    · simp [completeBipartiteGraph_adj] at hadj
    · rw [iSup_adj]; refine ⟨⟨(j'.val + (m - i.val)) % m, Nat.mod_lt _ i.pos⟩, ?_⟩
      simp only [bipartiteShiftFactor, IsOneFactor.toSimpleGraph_adj, bipartiteShiftPartner,
        Sum.inr.injEq, Fin.ext_iff]
      rw [Nat.add_mod_mod, add_comm i.val, add_assoc,
        Nat.sub_add_cancel (Nat.le_of_lt i.isLt), Nat.add_mod_right, Nat.mod_eq_of_lt j'.isLt]
    · rw [iSup_adj]; refine ⟨⟨(j.val + (m - i'.val)) % m, Nat.mod_lt _ j.pos⟩, ?_⟩
      simp only [bipartiteShiftFactor, IsOneFactor.toSimpleGraph_adj, bipartiteShiftPartner,
        Sum.inl.injEq, Fin.ext_iff]
      exact mod_add_sub_add_cancel j.isLt i'.isLt
    · simp [completeBipartiteGraph_adj] at hadj

/-- Union of cyclic `1`-factors of `K_{m, m}` over a subset of shifts `S : Finset (Fin m)`. -/
def bipartiteShiftUnion (m : ℕ) (S : Finset (Fin m)) : SimpleGraph (Fin m ⊕ Fin m) where
  Adj u v := ∃ s ∈ S, bipartiteShiftPartner m s u = v
  symm := ⟨fun _ _ ⟨s, hs, h⟩ ↦ ⟨s, hs, h ▸ bipartiteShiftPartner_involutive m s _⟩⟩
  loopless := ⟨fun v ⟨s, _, h⟩ ↦ by cases v <;> simp [bipartiteShiftPartner] at h⟩

/-- `bipartiteShiftUnion m S` is a spanning subgraph of `K_{m, m}`. -/
theorem bipartiteShiftUnion_le (m : ℕ) (S : Finset (Fin m)) :
    bipartiteShiftUnion m S ≤ completeBipartiteGraph m := by
  rintro u v ⟨s, _, rfl⟩; exact (isOneFactor_completeBipartiteGraph m s).2 u

/-- Every vertex in `bipartiteShiftUnion m S` has neighbour-set `ncard` equal to `S.card`. -/
theorem bipartiteShiftUnion_ncard_neighborSet (m : ℕ) (S : Finset (Fin m))
    (v : Fin m ⊕ Fin m) :
    ((bipartiteShiftUnion m S).neighborSet v).ncard = S.card := by
  have hbij : S ≃ (bipartiteShiftUnion m S).neighborSet v :=
    { toFun := fun ⟨s, hs⟩ ↦ ⟨bipartiteShiftPartner m s v, ⟨s, hs, rfl⟩⟩
      invFun := fun ⟨_, hw⟩ ↦ ⟨hw.choose, hw.choose_spec.1⟩
      left_inv := fun ⟨s, hs⟩ ↦ Subtype.ext (by
        have hw : ∃ s' ∈ S, bipartiteShiftPartner m s' v = bipartiteShiftPartner m s v :=
          ⟨s, hs, rfl⟩
        exact bipartiteShiftPartner_inj hw.choose_spec.2 rfl)
      right_inv := fun ⟨_, hw⟩ ↦ Subtype.ext hw.choose_spec.2 }
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr hbij, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Disjoint shift sets yield edge-disjoint spanning subgraphs of `K_{m, m}`. -/
theorem disjoint_bipartiteShiftUnion (m : ℕ) {S₁ S₂ : Finset (Fin m)} (hdisj : Disjoint S₁ S₂) :
    Disjoint (bipartiteShiftUnion m S₁) (bipartiteShiftUnion m S₂) := by
  rw [SimpleGraph.disjoint_left]
  rintro u v ⟨s₁, hs₁, h1⟩ ⟨s₂, hs₂, h2⟩
  exact Finset.disjoint_left.mp hdisj hs₁ (bipartiteShiftPartner_inj h1 h2 ▸ hs₂)

private lemma card_filter_fin_Ico {m a d : ℕ} (had : a + d ≤ m) :
    (Finset.univ.filter fun s : Fin m ↦ a ≤ s.val ∧ s.val < a + d).card = d := by
  refine (Finset.card_bij (fun s hs ↦
      (⟨s.val - a, by simp only [mem_filter] at hs; omega⟩ : Fin d)) ?_ ?_ ?_).trans
    (Finset.card_fin d)
  · intro _ _; exact mem_univ _
  · intro s₁ hs₁ s₂ hs₂ h
    simp only [mem_filter] at hs₁ hs₂; simp only [Fin.mk.injEq] at h; exact Fin.ext (by omega)
  · intro i _
    refine ⟨⟨a + i.val, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
    simp only [mem_filter, mem_univ, true_and]; omega

/-- Canonical `d`-regular spanning subgraph of `K_{m, m}` for `d ≤ m`. -/
def bipartiteRegularSubgraph (m d : ℕ) : SimpleGraph (Fin m ⊕ Fin m) :=
  bipartiteShiftUnion m (Finset.univ.filter fun s : Fin m ↦ s.val < d)

/-- `bipartiteRegularSubgraph m d` is a spanning subgraph of `K_{m, m}`. -/
theorem bipartiteRegularSubgraph_le (m d : ℕ) :
    bipartiteRegularSubgraph m d ≤ completeBipartiteGraph m :=
  bipartiteShiftUnion_le m _

/-- Every vertex in `bipartiteRegularSubgraph m d` (`d ≤ m`) has neighbour-set `ncard` equal
to `d`. -/
theorem bipartiteRegularSubgraph_ncard_neighborSet {m d : ℕ} (hd : d ≤ m) (v : Fin m ⊕ Fin m) :
    ((bipartiteRegularSubgraph m d).neighborSet v).ncard = d := by
  rw [bipartiteRegularSubgraph, bipartiteShiftUnion_ncard_neighborSet]
  simpa using card_filter_fin_Ico (m := m) (a := 0) (d := d) (by omega)

/-- For `x + r ≤ m`, `K_{m, m}` contains edge-disjoint `x`-regular and `r`-regular spanning
subgraphs. -/
theorem exists_disjoint_regular_subgraphs_completeBipartiteGraph {m x r : ℕ} (hxr : x + r ≤ m) :
    ∃ (Hx Hr : SimpleGraph (Fin m ⊕ Fin m)),
      Hx ≤ completeBipartiteGraph m ∧ Hr ≤ completeBipartiteGraph m ∧ Disjoint Hx Hr ∧
        (∀ v, (Hx.neighborSet v).ncard = x) ∧ (∀ v, (Hr.neighborSet v).ncard = r) := by
  let Sx : Finset (Fin m) := Finset.univ.filter fun s : Fin m ↦ s.val < x
  let Sr : Finset (Fin m) := Finset.univ.filter fun s : Fin m ↦ x ≤ s.val ∧ s.val < x + r
  have hdisjS : Disjoint Sx Sr := by
    rw [Finset.disjoint_left]; intro s hsx hsr; simp only [Sx, Sr, mem_filter] at hsx hsr; omega
  refine ⟨bipartiteRegularSubgraph m x, bipartiteShiftUnion m Sr,
    bipartiteRegularSubgraph_le m x, bipartiteShiftUnion_le m Sr,
    disjoint_bipartiteShiftUnion m hdisjS,
    bipartiteRegularSubgraph_ncard_neighborSet (by omega), fun v ↦ ?_⟩
  rw [bipartiteShiftUnion_ncard_neighborSet, card_filter_fin_Ico hxr]

/-- Explicit `2`-edge-colouring of `K_{r + x, r + x}` whose colour `0` spans the `x`-regular
cyclic shift subgraph and whose colour `1` spans the complementary `r`-regular subgraph. -/
noncomputable def completeBipartiteTwoColoring (x r : ℕ) :
    (completeBipartiteGraph (r + x)).EdgeLabeling (Fin 2) :=
  EdgeLabeling.mk
    (fun u v _ ↦
      let _ := Classical.decRel (bipartiteRegularSubgraph (r + x) x).Adj
      if (bipartiteRegularSubgraph (r + x) x).Adj u v then 0 else 1)
    (fun _ _ _ ↦ by classical simp only [adj_comm])

/-- Colour `0` of `completeBipartiteTwoColoring x r` is `bipartiteRegularSubgraph (r + x) x`. -/
theorem completeBipartiteTwoColoring_labelGraph_zero (x r : ℕ) :
    (completeBipartiteTwoColoring x r).labelGraph 0 = bipartiteRegularSubgraph (r + x) x := by
  classical
  ext u v
  simp only [EdgeLabeling.labelGraph_adj, ← EdgeLabeling.get_eq, completeBipartiteTwoColoring,
    EdgeLabeling.get_mk, ite_eq_left_iff]
  exact ⟨fun ⟨_, h⟩ ↦ by by_contra hnot; exact absurd (h hnot) (by decide),
    fun h ↦ ⟨bipartiteRegularSubgraph_le (r + x) x h, fun hnot ↦ absurd h hnot⟩⟩

/-- Colour `1` of `completeBipartiteTwoColoring x r` is the union of the remaining `r` cyclic
`1`-factors of `K_{r + x, r + x}`. -/
theorem completeBipartiteTwoColoring_labelGraph_one (x r : ℕ) :
    (completeBipartiteTwoColoring x r).labelGraph 1 =
      bipartiteShiftUnion (r + x) (Finset.univ.filter fun s : Fin (r + x) ↦ x ≤ s.val) := by
  classical
  have hpart_sup : bipartiteRegularSubgraph (r + x) x ⊔
      bipartiteShiftUnion (r + x) (Finset.univ.filter fun s : Fin (r + x) ↦ x ≤ s.val) =
      completeBipartiteGraph (r + x) := by
    rw [← (isKFactorization_completeBipartiteGraph (r + x)).iSup_eq]
    ext u v
    simp only [sup_adj, bipartiteRegularSubgraph, bipartiteShiftUnion, iSup_adj,
      bipartiteShiftFactor, IsOneFactor.toSimpleGraph_adj, mem_filter, mem_univ, true_and]
    exact ⟨by rintro (⟨s, _, hs⟩ | ⟨s, _, hs⟩) <;> exact ⟨s, hs⟩,
      fun ⟨s, hs⟩ ↦ if hsx : s.val < x then Or.inl ⟨s, hsx, hs⟩ else Or.inr ⟨s, by omega, hs⟩⟩
  have hpart_disj : Disjoint (bipartiteRegularSubgraph (r + x) x)
      (bipartiteShiftUnion (r + x) (Finset.univ.filter fun s : Fin (r + x) ↦ x ≤ s.val)) := by
    refine disjoint_bipartiteShiftUnion (r + x) ?_
    rw [Finset.disjoint_left]; intro s h1 h2; simp only [mem_filter] at h1 h2; omega
  ext u v
  simp only [EdgeLabeling.labelGraph_adj, ← EdgeLabeling.get_eq, completeBipartiteTwoColoring,
    EdgeLabeling.get_mk, ite_eq_right_iff]
  constructor
  · rintro ⟨hadj, h⟩
    have hnot : ¬ (bipartiteRegularSubgraph (r + x) x).Adj u v :=
      fun h0 ↦ absurd (h h0) (by decide)
    rw [← hpart_sup, sup_adj] at hadj; exact hadj.resolve_left hnot
  · intro hr
    have hnot : ¬ (bipartiteRegularSubgraph (r + x) x).Adj u v :=
      fun h0 ↦ SimpleGraph.disjoint_left.mp hpart_disj u v h0 hr
    exact ⟨bipartiteShiftUnion_le (r + x) _ hr, fun h0 ↦ absurd h0 hnot⟩

/-- In `completeBipartiteTwoColoring x r`, every vertex has colour-`0` degree `x` and colour-`1`
degree `r`. -/
theorem completeBipartiteTwoColoring_colorDeg (x r : ℕ) (v : Fin (r + x) ⊕ Fin (r + x)) :
    colorDeg (completeBipartiteTwoColoring x r) 0 v = x ∧
      colorDeg (completeBipartiteTwoColoring x r) 1 v = r := by
  constructor
  · simp only [colorDeg_def, completeBipartiteTwoColoring_labelGraph_zero]
    exact bipartiteRegularSubgraph_ncard_neighborSet (by omega) v
  · simp only [colorDeg_def, completeBipartiteTwoColoring_labelGraph_one,
      bipartiteShiftUnion_ncard_neighborSet]
    have hfilt : (Finset.univ.filter fun s : Fin (r + x) ↦ x ≤ s.val) =
        (Finset.univ.filter fun s : Fin (r + x) ↦ x ≤ s.val ∧ s.val < x + r) := by
      ext s; simp only [mem_filter, mem_univ, true_and]; omega
    rw [hfilt, card_filter_fin_Ico (a := x) (d := r) (by omega)]

end CompleteBipartiteFactorization

end Papers.arxiv_2312_08777
