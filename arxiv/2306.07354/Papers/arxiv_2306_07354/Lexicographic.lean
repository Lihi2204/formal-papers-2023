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

public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Papers.arxiv_2306_07354.CyclesChordal
public import Papers.arxiv_2306_07354.CohenMacaulay

import PaperLib.Combinatorics.SimpleGraph.SpacingCoarsening
import Mathlib.Data.Finset.Sort
import Mathlib.Order.PiLex
import Mathlib.Order.Sigma

/-!
# Lexicographic Products of Graphs ($G[\mathcal{H}]$)

This module formalizes the shellability, shedding-vertex, vertex-decomposability, and
Cohen–Macaulayness results for generalized lexicographic products (`SimpleGraph.subst`) from
Section 2.6 of Fahimeh Khosh-Ahang Ghasr's *"Vertex decomposability, shellability and
Cohen-Macaulayness of graphs upon graph operations"* (`arXiv:2306.07354v1`), proved under
standard Lean axioms.

## Main declarations

- `maximal_isIndepSet_subst_iff`: facet characterization for `G.subst H`.
- `isShellableGraph_subst_iff_of_eq_bot`, `isShellableGraph_of_subst`,
  `eq_top_or_eq_top_of_isShellableGraph_subst`, `isVertexCover_eq_top_of_isShellableGraph_subst`,
  `not_isShellableGraph_subst_of_ncard_lt_vertexCoverNum`: shellability obstructions and vertex
  covers.
- `isShellableGraph_subst_of_shelling`, `isShellableGraph_subst_of_forall_eq_top`,
  `isShellableGraph_subst_of_eq_top_of_subsingleton_ne_top`,
  `isShellableGraph_subst_of_eq_top_of_card_le`, `exampleGraphC`,
  `isShellableGraph_exampleGraphC_subst`, `isCohenMacaulayGraph_subst_of_eq_top`,
  `isCohenMacaulayGraph_subst_of_eq_top_of_card_le`: lexicographic shellings and examples.
- `isSheddingVertex_subst_of_isCycleFree_five`, `isSheddingVertex_subst_of_isSheddingVertex`,
  `isSheddingVertex_subst_imp`, `subsingleton_or_isSheddingVertex_of_isSheddingVertex_subst`:
  shedding vertices of `G.subst H`.
- `isVertexDecomposable_subst_iff_of_forall_eq_top`, `isVertexDecomposable_subst_iff_of_eq_bot`,
  `exists_eq_top_of_isVertexDecomposable_subst`, `isVertexDecomposable_of_subst`,
  `isCohenMacaulayGraph_of_subst`: vertex decomposability and Cohen–Macaulay descent.

## Source correspondence

- Section 2.6 (`arXiv:2306.07354`, lines 351–542): facet characterization (line 356),
  `\label{shell}` (Theorem 2.13), vertex-cover corollary (lines 395–401), `\label{shell2}`
  (Theorem 2.15), `\label{example}` (Examples 2.16), `\label{cor2.16}` (Corollary 2.17),
  `\label{lemma2.10}` (Proposition 2.18), `\label{2.15}` (Theorem 2.19), and the final
  Cohen–Macaulay corollary (lines 536–541).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_07354

/-! ### 0. Facet Structure of `SimpleGraph.subst` -/

section FacetStructure

private abbrev substBase {V : Type*} {W : V → Type*} (K : Set (Σ x : V, W x)) : Set V :=
  Sigma.fst '' K

private abbrev substFiberSet {V : Type*} {W : V → Type*} (K : Set (Σ x : V, W x)) (x : V) :
    Set (W x) := {w : W x | (⟨x, w⟩ : Σ z : V, W z) ∈ K}

private abbrev substLift {V : Type*} {W : V → Type*} (B : Set V) (A : ∀ x : V, Set (W x)) :
    Set (Σ x : V, W x) := {p : Σ x : V, W x | p.1 ∈ B ∧ p.2 ∈ A p.1}

private lemma substFiberSet_substLift_of_mem {V : Type*} {W : V → Type*} {B : Set V}
    {A : ∀ x : V, Set (W x)} {x : V} (hx : x ∈ B) : substFiberSet (substLift B A) x = A x := by
  ext w; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩

private lemma substBase_substLift {V : Type*} {W : V → Type*} {B : Set V}
    {A : ∀ x : V, Set (W x)} (hA : ∀ x ∈ B, (A x).Nonempty) : substBase (substLift B A) = B := by
  ext x; refine ⟨fun ⟨p, hp, hpx⟩ ↦ hpx ▸ hp.1, fun hx ↦ ?_⟩
  obtain ⟨w, hw⟩ := hA x hx; exact ⟨⟨x, w⟩, ⟨hx, hw⟩, rfl⟩

private lemma exists_maximal_isIndepSet {U : Type*} {Q : SimpleGraph U} {S : Set U}
    (hS : Q.IsIndepSet S) : ∃ M : Set U, S ⊆ M ∧ Maximal Q.IsIndepSet M := by
  refine zorn_subset_nonempty {A | Q.IsIndepSet A} (fun c hc hchain _ ↦ ?_) S hS
  refine ⟨⋃₀ c, fun a ha b hb hab hadj ↦ ?_, fun A hAc ↦ Set.subset_sUnion_of_mem hAc⟩
  obtain ⟨A, hAc, haA⟩ := Set.mem_sUnion.mp ha; obtain ⟨B, hBc, hbB⟩ := Set.mem_sUnion.mp hb
  exact (hchain.total hAc hBc).elim (fun hAB ↦ hc hBc (hAB haA) hbB hab hadj)
    (fun hBA ↦ hc hAc haA (hBA hbB) hab hadj)

private lemma nonempty_of_maximal_isIndepSet {U : Type*} [Nonempty U] {Q : SimpleGraph U}
    {S : Set U} (hS : Maximal Q.IsIndepSet S) : S.Nonempty := by
  obtain ⟨u₀⟩ := ‹Nonempty U›
  by_cases hu₀ : u₀ ∈ S; · exact ⟨u₀, hu₀⟩
  obtain ⟨v, hv, -⟩ := (SimpleGraph.maximal_isIndepSet_iff_forall_exists_adj.mp hS).2 u₀ hu₀
  exact ⟨v, hv⟩

private lemma eq_singleton_of_maximal_top {U : Type*} [Nonempty U] {S : Set U}
    (hS : Maximal (⊤ : SimpleGraph U).IsIndepSet S) : ∃ u : U, S = {u} := by
  obtain ⟨u, hu⟩ := nonempty_of_maximal_isIndepSet hS
  refine ⟨u, Set.Subset.antisymm (fun v hv ↦ ?_) (Set.singleton_subset_iff.mpr hu)⟩
  by_contra hvu; have huv : u ≠ v := fun h ↦ hvu (Set.mem_singleton_iff.mpr h.symm)
  exact hS.prop hu hv huv ((SimpleGraph.top_adj u v).mpr huv)

private lemma isIndepSet_subst_iff {V : Type*} {W : V → Type*} {G : SimpleGraph V}
    {H : ∀ x : V, SimpleGraph (W x)} {K : Set (Σ x : V, W x)} :
    (G.subst H).IsIndepSet K ↔
      G.IsIndepSet (substBase K) ∧ ∀ x : V, (H x).IsIndepSet (substFiberSet K x) := by
  refine ⟨fun hK ↦ ⟨fun x hx y hy hxy hadj ↦ ?_, fun x u hu v hv huv hadj ↦ ?_⟩,
    fun ⟨hB, hF⟩ ⟨x, u⟩ hu ⟨y, v⟩ hv hpq hadj ↦ ?_⟩
  · obtain ⟨⟨_, wx⟩, hwx, rfl⟩ := hx; obtain ⟨⟨_, wy⟩, hwy, rfl⟩ := hy
    exact hK hwx hwy (fun h ↦ hxy (congrArg Sigma.fst h))
      ((SimpleGraph.subst_adj_mk_of_ne hxy).mpr hadj)
  · exact hK hu hv (fun h ↦ huv (eq_of_heq (Sigma.mk.inj_iff.mp h).2))
      (SimpleGraph.subst_adj_mk_same.mpr hadj)
  · rcases eq_or_ne x y with rfl | hxy
    · exact hF x hu hv (fun h ↦ hpq (congrArg (Sigma.mk x) h))
        (SimpleGraph.subst_adj_mk_same.mp hadj)
    · exact hB ⟨⟨x, u⟩, hu, rfl⟩ ⟨⟨y, v⟩, hv, rfl⟩ hxy
        ((SimpleGraph.subst_adj_mk_of_ne hxy).mp hadj)

/-- A subset `K` of `Σ x : V, W x` is a maximal independent set of `G.subst H` (when every fiber
`W x` is nonempty) if and only if its base projection `Sigma.fst '' K` is a maximal independent
set of `G` and for every `x ∈ Sigma.fst '' K`, `{w : W x | ⟨x, w⟩ ∈ K}` is a maximal independent
set of `H x`. -/
theorem maximal_isIndepSet_subst_iff {V : Type*} {W : V → Type*} [∀ x, Nonempty (W x)]
    {G : SimpleGraph V} {H : ∀ x : V, SimpleGraph (W x)} {K : Set (Σ x : V, W x)} :
    Maximal (G.subst H).IsIndepSet K ↔
      Maximal G.IsIndepSet (Sigma.fst '' K) ∧
        ∀ x ∈ Sigma.fst '' K, Maximal (H x).IsIndepSet {w : W x | (⟨x, w⟩ : Σ z, W z) ∈ K} := by
  rw [SimpleGraph.maximal_isIndepSet_iff_forall_exists_adj,
    SimpleGraph.maximal_isIndepSet_iff_forall_exists_adj, isIndepSet_subst_iff]
  refine ⟨fun ⟨⟨hBind, hFind⟩, hDom⟩ ↦ ⟨⟨hBind, fun z hz ↦ ?_⟩, fun x hx ↦ ?_⟩,
    fun ⟨⟨hBind, hBdom⟩, hFmax⟩ ↦ ⟨⟨hBind, fun x ↦ ?_⟩, fun ⟨z, wz⟩ hzK ↦ ?_⟩⟩
  · obtain ⟨wz⟩ := ‹∀ x, Nonempty (W x)› z
    obtain ⟨⟨u, wu⟩, huK, hadj⟩ := hDom ⟨z, wz⟩ fun hm ↦ hz ⟨⟨z, wz⟩, hm, rfl⟩
    exact ⟨u, ⟨⟨u, wu⟩, huK, rfl⟩,
      (SimpleGraph.subst_adj_mk_of_ne (fun h ↦ hz ⟨⟨u, wu⟩, huK, h⟩)).mp hadj⟩
  · rw [SimpleGraph.maximal_isIndepSet_iff_forall_exists_adj]
    refine ⟨hFind x, fun w hw ↦ ?_⟩; obtain ⟨⟨u, wu⟩, huK, hadj⟩ := hDom ⟨x, w⟩ hw
    rcases eq_or_ne u x with rfl | hux
    · exact ⟨wu, huK, SimpleGraph.subst_adj_mk_same.mp hadj⟩
    · exact False.elim (hBind ⟨⟨u, wu⟩, huK, rfl⟩ hx hux
        ((SimpleGraph.subst_adj_mk_of_ne hux).mp hadj))
  · by_cases hx : x ∈ substBase K
    · exact (hFmax x hx).prop
    · exact fun w hw _ _ _ _ ↦ (hx ⟨⟨x, w⟩, hw, rfl⟩).elim
  · by_cases hz : z ∈ substBase K
    · obtain ⟨w', hw'K, hadj⟩ :=
        (SimpleGraph.maximal_isIndepSet_iff_forall_exists_adj.mp (hFmax z hz)).2 wz hzK
      exact ⟨⟨z, w'⟩, hw'K, SimpleGraph.subst_adj_mk_same.mpr hadj⟩
    · obtain ⟨_, ⟨⟨u, wu⟩, huK, rfl⟩, hadj⟩ := hBdom z hz
      exact ⟨⟨u, wu⟩, huK, (SimpleGraph.subst_adj_mk_of_ne hadj.ne).mpr hadj⟩

private lemma maximal_isIndepSet_subst_iff' {V : Type*} {W : V → Type*} [∀ x, Nonempty (W x)]
    {G : SimpleGraph V} {H : ∀ x : V, SimpleGraph (W x)} {K : Set (Σ x : V, W x)} :
    Maximal (G.subst H).IsIndepSet K ↔ Maximal G.IsIndepSet (substBase K) ∧
      ∀ x ∈ substBase K, Maximal (H x).IsIndepSet (substFiberSet K x) :=
  maximal_isIndepSet_subst_iff

private lemma maximal_isIndepSet_substLift {V : Type*} {W : V → Type*} [∀ x, Nonempty (W x)]
    {G : SimpleGraph V} {H : ∀ x : V, SimpleGraph (W x)} {B : Set V} {A : ∀ x : V, Set (W x)}
    (hB : Maximal G.IsIndepSet B) (hA : ∀ x ∈ B, Maximal (H x).IsIndepSet (A x)) :
    Maximal (G.subst H).IsIndepSet (substLift B A) := by
  have hBase := substBase_substLift fun x hx ↦ nonempty_of_maximal_isIndepSet (hA x hx)
  rw [maximal_isIndepSet_subst_iff', hBase]
  exact ⟨hB, fun x hx ↦ by rw [substFiberSet_substLift_of_mem hx]; exact hA x hx⟩

private abbrev substSingleLift {V : Type*} {W : V → Type*} (F₀ : Set V) (x : V)
    (B : ∀ z : V, Set (W z)) (A : Set (W x)) : Set (Σ z : V, W z) :=
  (Sigma.mk x '' A) ∪ {p : Σ z : V, W z | p.1 ∈ F₀ ∧ p.1 ≠ x ∧ p.2 ∈ B p.1}

private lemma substSingleLift_props {V : Type*} {W : V → Type*} [∀ z, Nonempty (W z)]
    {G : SimpleGraph V} {H : ∀ z : V, SimpleGraph (W z)} {F₀ : Set V} {x : V}
    (hF₀ : Maximal G.IsIndepSet F₀) (hxF₀ : x ∈ F₀) {B : ∀ z : V, Set (W z)}
    (hB : ∀ z, Maximal (H z).IsIndepSet (B z)) :
    (∀ {A : Set (W x)}, A.Nonempty → substBase (substSingleLift F₀ x B A) = F₀) ∧
    (∀ A : Set (W x), substFiberSet (substSingleLift F₀ x B A) x = A) ∧
    (∀ (A : Set (W x)) {z : V}, z ∈ F₀ → z ≠ x →
      substFiberSet (substSingleLift F₀ x B A) z = B z) ∧
    (∀ {A : Set (W x)}, Maximal (H x).IsIndepSet A →
      Maximal (G.subst H).IsIndepSet (substSingleLift F₀ x B A)) := by
  have hbase : ∀ {A : Set (W x)}, A.Nonempty → substBase (substSingleLift F₀ x B A) = F₀ := by
    intro A ⟨w₀, hw₀⟩; ext z; refine ⟨?_, fun hz ↦ ?_⟩
    · rintro ⟨p, ⟨_, _, rfl⟩ | ⟨hzF₀, _, _⟩, rfl⟩ <;> assumption
    · by_cases hzx : z = x
      · subst hzx; exact ⟨⟨z, w₀⟩, Or.inl ⟨w₀, hw₀, rfl⟩, rfl⟩
      · obtain ⟨wz, hwz⟩ := nonempty_of_maximal_isIndepSet (hB z)
        exact ⟨⟨z, wz⟩, Or.inr ⟨hz, hzx, hwz⟩, rfl⟩
  have hfibx : ∀ A : Set (W x), substFiberSet (substSingleLift F₀ x B A) x = A := fun A ↦ by
    ext w; refine ⟨?_, fun hw ↦ Or.inl ⟨w, hw, rfl⟩⟩
    exact fun h ↦ h.elim (fun ⟨w', hw', heq⟩ ↦ (eq_of_heq (Sigma.mk.inj_iff.mp heq).2) ▸ hw')
      fun ⟨_, hne, _⟩ ↦ (hne rfl).elim
  have hfibne : ∀ (A : Set (W x)) {z : V}, z ∈ F₀ → z ≠ x →
      substFiberSet (substSingleLift F₀ x B A) z = B z := fun A {z} hz hzx ↦ by
    ext w; refine ⟨?_, fun hw ↦ Or.inr ⟨hz, hzx, hw⟩⟩
    exact fun h ↦ h.elim (fun ⟨_, _, heq⟩ ↦ (hzx (Sigma.mk.inj_iff.mp heq).1.symm).elim)
      fun ⟨_, _, hw⟩ ↦ hw
  refine ⟨hbase, hfibx, hfibne, fun {A} hA ↦ ?_⟩
  rw [maximal_isIndepSet_subst_iff', hbase (nonempty_of_maximal_isIndepSet hA)]
  refine ⟨hF₀, fun z hz ↦ ?_⟩
  by_cases hzx : z = x; · subst hzx; rw [hfibx]; exact hA
  rw [hfibne A hz hzx]; exact hB z

end FacetStructure

/-! ### 1. Shellability of `G.subst H` and Vertex Covers -/

section ShellabilityAndVertexCovers

private def substReindexIso {V₁ V₂ : Type*} {W : V₂ → Type*} (e : V₁ ≃ V₂)
    (G : SimpleGraph V₂) (H : ∀ x : V₂, SimpleGraph (W x)) :
    (G.comap e).subst (fun k ↦ H (e k)) ≃g G.subst H where
  toEquiv := Equiv.sigmaCongrLeft e
  map_rel_iff' {a b} := by
    rcases a with ⟨i, wi⟩; rcases b with ⟨j, wj⟩
    rcases eq_or_ne i j with rfl | hij
    · simp only [Equiv.sigmaCongrLeft_apply, SimpleGraph.subst_adj_mk_same]
    · simp only [Equiv.sigmaCongrLeft_apply, SimpleGraph.subst_adj_mk_of_ne hij,
        SimpleGraph.subst_adj_mk_of_ne (e.injective.ne hij), SimpleGraph.comap_adj]

private lemma isShellableGraph_subst_of_shelling_fin {n : ℕ} {W : Fin n → Type*}
    [∀ x, Nonempty (W x)] {G : SimpleGraph (Fin n)} {H : ∀ x : Fin n, SimpleGraph (W x)}
    (hH : ∀ x : Fin n, IsShellableGraph (H x))
    {m : ℕ} {F : Fin m → Set (Fin n)} (hF : IsGraphShelling G F)
    (hComp : ∀ ⦃i j : Fin m⦄, i < j →
      ∃ u ∈ F j \ F i, ∃ l : Fin m, l < j ∧ F j \ F l = {u} ∧ H u = ⊤) :
    IsShellableGraph (G.subst H) := by
  classical
  choose mx Fh hFh using fun x : Fin n ↦ isShellableGraph_iff.mp (hH x)
  have hmx_pos : ∀ x : Fin n, 0 < mx x := fun x ↦
    ((hFh x).2.2.1 _ (exists_maximal_isIndepSet (Q := H x) (Set.pairwise_empty _)).choose_spec.2
      ).choose.pos
  let z₀ : ∀ x : Fin n, Fin (mx x) := fun x ↦ ⟨0, hmx_pos x⟩
  let Coord := ∀ x : Fin n, Fin (mx x)
  let Amb := Σₗ _ : Fin m, Lex Coord
  let _ : Fintype Amb := Fintype.ofFinite Amb
  let IsValid : Amb → Prop := fun p ↦
    ∀ x : Fin n, x ∉ F (ofLex p).1 → ofLex (ofLex p).2 x = z₀ x
  let evalFacet : Amb → Set (Σ x : Fin n, W x) := fun p ↦
    substLift (F (ofLex p).1) (fun x ↦ Fh x (ofLex (ofLex p).2 x))
  let s : Finset Amb := Finset.univ.filter IsValid
  let ord : Fin s.card ≃o ↥s := s.orderIsoOfFin rfl
  let Φ : Fin s.card → Set (Σ x : Fin n, W x) := fun r ↦ evalFacet (ord r).1
  rw [isShellableGraph_iff]
  refine ⟨s.card, Φ, fun r ↦ maximal_isIndepSet_substLift (hF.1 _) fun x _ ↦ (hFh x).1 _,
    fun r₁ r₂ hEq ↦ ?_, fun K hK ↦ ?_, fun r₁ r₂ hlt ↦ ?_⟩
  · apply ord.injective; apply Subtype.ext
    have hEq' : evalFacet (ord r₁).1 = evalFacet (ord r₂).1 := hEq
    have hp₁ : IsValid (ord r₁).1 := (Finset.mem_filter.mp (ord r₁).2).2
    have hp₂ : IsValid (ord r₂).1 := (Finset.mem_filter.mp (ord r₂).2).2
    have hB₁ : substBase (evalFacet (ord r₁).1) = F (ofLex (ord r₁).1).1 :=
      substBase_substLift fun x _ ↦ nonempty_of_maximal_isIndepSet ((hFh x).1 _)
    have hB₂ : substBase (evalFacet (ord r₂).1) = F (ofLex (ord r₂).1).1 :=
      substBase_substLift fun x _ ↦ nonempty_of_maximal_isIndepSet ((hFh x).1 _)
    have hi : (ofLex (ord r₁).1).1 = (ofLex (ord r₂).1).1 :=
      hF.2.1 (hB₁.symm.trans ((congrArg substBase hEq').trans hB₂))
    have hc : (ofLex (ord r₁).1).2 = (ofLex (ord r₂).1).2 := by
      apply ofLex.injective; ext x
      by_cases hx : x ∈ F (ofLex (ord r₁).1).1
      · have hf₁ := substFiberSet_substLift_of_mem
          (A := fun z ↦ Fh z (ofLex (ofLex (ord r₁).1).2 z)) hx
        have hf₂ := substFiberSet_substLift_of_mem
          (A := fun z ↦ Fh z (ofLex (ofLex (ord r₂).1).2 z)) (hi ▸ hx)
        exact congrArg Fin.val ((hFh x).2.1
          (hf₁.symm.trans ((congrArg (fun S ↦ substFiberSet S x) hEq').trans hf₂)))
      · rw [hp₁ x hx, hp₂ x (hi ▸ hx)]
    exact ofLex.injective (Sigma.ext hi (heq_of_eq hc))
  · obtain ⟨hKbase, hKfib⟩ := maximal_isIndepSet_subst_iff'.mp hK
    obtain ⟨i, hi⟩ := hF.2.2.1 (substBase K) hKbase
    let c : Coord := fun x ↦
      if hx : x ∈ F i then
        ((hFh x).2.2.1 (substFiberSet K x) (hKfib x (hi ▸ hx))).choose
      else z₀ x
    let p : Amb := toLex ⟨i, toLex c⟩
    have hp : p ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ p, fun x hx ↦ by
      dsimp only [p, c, ofLex_toLex]; split_ifs with h; · exact (hx h).elim
      rfl⟩
    refine ⟨ord.symm ⟨p, hp⟩, ?_⟩
    change evalFacet (ord (ord.symm ⟨p, hp⟩)).1 = K
    rw [ord.apply_symm_apply]; ext ⟨x, w⟩
    change x ∈ F i ∧ w ∈ Fh x (c x) ↔ ⟨x, w⟩ ∈ K; rw [hi]
    by_cases hx : x ∈ substBase K
    · have hc_eq : Fh x (c x) = substFiberSet K x := by
        have hxF : x ∈ F i := hi.symm ▸ hx; dsimp only [c]; split_ifs
        exact ((hFh x).2.2.1 (substFiberSet K x) (hKfib x hx)).choose_spec
      rw [hc_eq]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩
    · exact ⟨fun h ↦ (hx h.1).elim, fun h ↦ (hx ⟨⟨x, w⟩, h, rfl⟩).elim⟩
  · have hp_lt : (ord r₁).1 < (ord r₂).1 := ord.strictMono hlt
    have hp₁ : IsValid (ord r₁).1 := (Finset.mem_filter.mp (ord r₁).2).2
    have hp₂ : IsValid (ord r₂).1 := (Finset.mem_filter.mp (ord r₂).2).2
    rcases h₁ : ofLex (ord r₁).1 with ⟨i, lc₁⟩; rcases h₂ : ofLex (ord r₂).1 with ⟨j, lc₂⟩
    let c₁ : Coord := ofLex lc₁; let c₂ : Coord := ofLex lc₂
    have hr₁_eq : (ord r₁).1 = toLex ⟨i, toLex c₁⟩ := congrArg toLex h₁
    have hr₂_eq : (ord r₂).1 = toLex ⟨j, toLex c₂⟩ := congrArg toLex h₂
    rw [hr₁_eq, hr₂_eq] at hp_lt
    rcases Sigma.Lex.lt_def.mp hp_lt with hij | ⟨hij_eq, hlex⟩
    · change i < j at hij
      obtain ⟨u, ⟨huFj, huFi⟩, l, hlj, hdiff, hHu⟩ := hComp hij
      obtain ⟨y, hy_eq⟩ := eq_singleton_of_maximal_top (hHu ▸ (hFh u).1 (c₂ u))
      let c' : Coord := fun z ↦ if z ∈ F l ∧ z ∈ F j then c₂ z else z₀ z
      let p' : Amb := toLex ⟨l, toLex c'⟩
      have hp'_mem : p' ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hz ↦ by
        dsimp only [p', c', ofLex_toLex]; split_ifs with h; · exact (hz h.1).elim
        rfl⟩
      let r' : Fin s.card := ord.symm ⟨p', hp'_mem⟩
      have hr'_lt : r' < r₂ := by
        rw [← ord.lt_iff_lt, ord.apply_symm_apply, ← Subtype.coe_lt_coe, Subtype.coe_mk, hr₂_eq]
        exact Sigma.Lex.left _ _ hlj
      refine ⟨⟨u, y⟩, ?_, r', hr'_lt, ?_⟩
      · change ⟨u, y⟩ ∈ evalFacet (ord r₂).1 \ evalFacet (ord r₁).1; rw [hr₁_eq, hr₂_eq]
        exact ⟨⟨huFj, by change y ∈ Fh u (c₂ u); rw [hy_eq]; exact Set.mem_singleton y⟩,
          fun h ↦ huFi h.1⟩
      · change evalFacet (ord r₂).1 \ evalFacet (ord r').1 = {⟨u, y⟩}
        rw [hr₂_eq, congrArg Subtype.val (ord.apply_symm_apply ⟨p', hp'_mem⟩)]; ext ⟨z, w⟩
        simp only [evalFacet, p', ofLex_toLex, Set.mem_ofPred_eq, Set.mem_sdiff,
          Set.mem_singleton_iff]
        refine ⟨fun ⟨⟨hzFj, hw⟩, hnot⟩ ↦ ?_, fun hzw ↦ ?_⟩
        · by_cases hzu : z = u
          · subst hzu; rw [hy_eq, Set.mem_singleton_iff] at hw
            exact Sigma.mk.inj_iff.mpr ⟨rfl, heq_of_eq hw⟩
          · exfalso
            have hzFl : z ∈ F l := by
              by_contra hznl; have hzm : z ∈ F j \ F l := ⟨hzFj, hznl⟩
              rw [hdiff, Set.mem_singleton_iff] at hzm; exact hzu hzm
            refine hnot ⟨hzFl, by dsimp only [c']; split_ifs with h; exacts [hw,
              (h ⟨hzFl, hzFj⟩).elim]⟩
        · obtain ⟨rfl, hwy⟩ := Sigma.mk.inj_iff.mp hzw; cases eq_of_heq hwy
          have hul : z ∉ F l := (hdiff ▸ Set.mem_singleton z : z ∈ F j \ F l).2
          exact ⟨⟨huFj, hy_eq ▸ Set.mem_singleton w⟩, fun h ↦ hul h.1⟩
    · cases hij_eq; obtain ⟨x, _, hcx_lt⟩ := hlex; change c₁ x < c₂ x at hcx_lt
      have hxFi : x ∈ F i := by
        by_contra hxn
        have h1 : c₁ x = z₀ x := by simpa [hr₁_eq] using hp₁ x (by simpa [hr₁_eq] using hxn)
        have h2 : c₂ x = z₀ x := by simpa [hr₂_eq] using hp₂ x (by simpa [hr₂_eq] using hxn)
        rw [h1, h2] at hcx_lt; exact lt_irrefl _ hcx_lt
      obtain ⟨y, ⟨hy₂, hy₁⟩, a, ha_lt, ha_diff⟩ := (hFh x).2.2.2 hcx_lt
      let c' : Coord := Function.update c₂ x a
      let p' : Amb := toLex ⟨i, toLex c'⟩
      have hp'_mem : p' ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hz ↦ by
        dsimp only [p', ofLex_toLex] at hz
        have hzx : z ≠ x := fun h ↦ hz (h ▸ hxFi)
        dsimp only [p', c', ofLex_toLex]; rw [Function.update_of_ne hzx]
        simpa [hr₂_eq] using hp₂ z (by simpa [hr₂_eq] using hz)⟩
      let r' : Fin s.card := ord.symm ⟨p', hp'_mem⟩
      have hr'_lt : r' < r₂ := by
        rw [← ord.lt_iff_lt, ord.apply_symm_apply, ← Subtype.coe_lt_coe, Subtype.coe_mk, hr₂_eq]
        exact Sigma.Lex.right _ _ (Pi.toLex_update_lt_self_iff.mpr ha_lt)
      refine ⟨⟨x, y⟩, ?_, r', hr'_lt, ?_⟩
      · change ⟨x, y⟩ ∈ evalFacet (ord r₂).1 \ evalFacet (ord r₁).1
        rw [hr₁_eq, hr₂_eq]; exact ⟨⟨hxFi, hy₂⟩, fun h ↦ hy₁ h.2⟩
      · change evalFacet (ord r₂).1 \ evalFacet (ord r').1 = {⟨x, y⟩}
        rw [hr₂_eq, congrArg Subtype.val (ord.apply_symm_apply ⟨p', hp'_mem⟩)]
        ext ⟨z, w⟩
        simp only [evalFacet, p', ofLex_toLex, Set.mem_ofPred_eq, Set.mem_sdiff,
          Set.mem_singleton_iff]
        refine ⟨fun ⟨⟨hzFi, hw⟩, hnot⟩ ↦ ?_, fun hzw ↦ ?_⟩
        · by_cases hzx : z = x
          · subst hzx
            have hwna : w ∉ Fh z a := fun hwa ↦ hnot ⟨hzFi, by
              dsimp only [c']; rw [Function.update_self]; exact hwa⟩
            have hwm : w ∈ Fh z (c₂ z) \ Fh z a := ⟨hw, hwna⟩
            rw [ha_diff, Set.mem_singleton_iff] at hwm
            exact Sigma.mk.inj_iff.mpr ⟨rfl, heq_of_eq hwm⟩
          · exact False.elim (hnot ⟨hzFi, by
              dsimp only [c']; rw [Function.update_of_ne hzx]; exact hw⟩)
        · obtain ⟨rfl, hwy⟩ := Sigma.mk.inj_iff.mp hzw; cases eq_of_heq hwy
          have hwm : w ∈ Fh z (c₂ z) \ Fh z a := ha_diff ▸ Set.mem_singleton w
          refine ⟨⟨hxFi, hwm.1⟩, fun ⟨_, hwa⟩ ↦ hwm.2 ?_⟩
          dsimp only [c'] at hwa; rwa [Function.update_self] at hwa

private lemma isShellableGraph_subst_of_graphShelling {V : Type*} {W : V → Type*} [Finite V]
    [∀ x, Nonempty (W x)] {G : SimpleGraph V} {H : ∀ x : V, SimpleGraph (W x)}
    (hH : ∀ x : V, IsShellableGraph (H x))
    {m : ℕ} {F : Fin m → Set V} (hF : IsGraphShelling G F)
    (hComp : ∀ ⦃i j : Fin m⦄, i < j →
      ∃ u ∈ F j \ F i, ∃ l : Fin m, l < j ∧ F j \ F l = {u} ∧ H u = ⊤) :
    IsShellableGraph (G.subst H) := by
  classical
  let ev : Fin (Nat.card V) ≃ V := (Finite.equivFin V).symm
  let eBase : G.comap ev ≃g G := { toEquiv := ev, map_rel_iff' := Iff.rfl }
  have hF' : IsGraphShelling (G.comap ev) (fun i ↦ eBase.symm '' F i) :=
    Iso.isGraphShelling eBase.symm hF
  have hComp' : ∀ ⦃i j : Fin m⦄, i < j →
      ∃ u ∈ (eBase.symm '' F j) \ (eBase.symm '' F i),
        ∃ l : Fin m, l < j ∧ (eBase.symm '' F j) \ (eBase.symm '' F l) = {u} ∧ H (ev u) = ⊤ := by
    intro i j hij
    obtain ⟨u, ⟨huFj, huFi⟩, l, hlj, hdiff, hHu⟩ := hComp hij
    refine ⟨ev.symm u, ⟨⟨u, huFj, rfl⟩, fun ⟨v, hvFi, hve⟩ ↦ huFi (ev.symm.injective hve ▸ hvFi)⟩,
      l, hlj, ?_, by rw [ev.apply_symm_apply]; exact hHu⟩
    change ev.symm '' F j \ ev.symm '' F l = {ev.symm u}
    rw [← Set.image_sdiff ev.symm.injective, hdiff, Set.image_singleton]
  exact (Iso.isShellableGraph_iff (substReindexIso ev G H)).mp
    (isShellableGraph_subst_of_shelling_fin (fun k ↦ hH (ev k)) hF' hComp')

/-- If `G.subst H` is shellable and every fiber `W x` is nonempty, then every fiber graph `H x` is
shellable. -/
theorem isShellableGraph_of_subst {V : Type*} {W : V → Type*} [∀ x, Nonempty (W x)]
    {G : SimpleGraph V} {H : ∀ x : V, SimpleGraph (W x)}
    (hSh : IsShellableGraph (G.subst H)) (x : V) : IsShellableGraph (H x) := by
  classical
  obtain ⟨m, K, hK⟩ := isShellableGraph_iff.mp hSh
  obtain ⟨F₀, hxF₀sub, hF₀max⟩ :=
    exists_maximal_isIndepSet (Q := G) (S := {x}) (Set.pairwise_singleton _ _)
  have hxF₀ : x ∈ F₀ := hxF₀sub (Set.mem_singleton x)
  choose B hB using fun z : V ↦ exists_maximal_isIndepSet (Q := H z) (Set.pairwise_empty _)
  obtain ⟨hL_base, hL_fib_x, hL_fib_ne, hL_max⟩ :=
    substSingleLift_props (H := H) hF₀max hxF₀ fun z ↦ (hB z).2
  let L : Set (W x) → Set (Σ z : V, W z) := substSingleLift F₀ x B
  let P : Fin m → Prop := fun r ↦
    substBase (K r) = F₀ ∧ ∀ z ∈ F₀, z ≠ x → substFiberSet (K r) z = B z
  have hKr_eq_L : ∀ {r : Fin m}, P r → K r = L (substFiberSet (K r) x) := by
    intro r ⟨hbase, hfib⟩; ext ⟨z, w⟩; constructor
    · intro hzw
      have hzF₀ : z ∈ F₀ := hbase ▸ ⟨⟨z, w⟩, hzw, rfl⟩
      by_cases hzx : z = x
      · subst hzx; exact Or.inl ⟨w, hzw, rfl⟩
      · exact Or.inr ⟨hzF₀, hzx, by rw [← hfib z hzF₀ hzx]; exact hzw⟩
    · rintro (⟨w', hw', heq⟩ | ⟨hzF₀, hzx, hwB⟩)
      · cases heq; exact hw'
      · rw [← hfib z hzF₀ hzx] at hwB; exact hwB
  let s : Finset (Fin m) := Finset.univ.filter P
  let ι : Fin s.card ≃o ↥s := s.orderIsoOfFin rfl
  let F' : Fin s.card → Set (W x) := fun a ↦ substFiberSet (K (ι a).1) x
  rw [isShellableGraph_iff]
  refine ⟨s.card, F', fun a ↦ ?_, fun a b hab ↦ ?_, fun A hA ↦ ?_, fun a b hab ↦ ?_⟩
  · have hPa : P (ι a).1 := (Finset.mem_filter.mp (ι a).2).2
    exact (maximal_isIndepSet_subst_iff'.mp (hK.1 (ι a).1)).2 x (hPa.1.symm ▸ hxF₀)
  · have hPa : P (ι a).1 := (Finset.mem_filter.mp (ι a).2).2
    have hPb : P (ι b).1 := (Finset.mem_filter.mp (ι b).2).2
    exact ι.injective (Subtype.ext (hK.2.1
      ((hKr_eq_L hPa).trans ((congrArg L hab).trans (hKr_eq_L hPb).symm))))
  · obtain ⟨r, hr⟩ := hK.2.2.1 (L A) (hL_max hA)
    have hPr : P r := ⟨by rw [hr]; exact hL_base (nonempty_of_maximal_isIndepSet hA),
      fun z hz hzx ↦ by rw [hr]; exact hL_fib_ne A hz hzx⟩
    have hrs : r ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hPr⟩
    refine ⟨ι.symm ⟨r, hrs⟩, ?_⟩
    change substFiberSet (K (ι (ι.symm ⟨r, hrs⟩)).1) x = A
    rw [ι.apply_symm_apply]; change substFiberSet (K r) x = A; rw [hr, hL_fib_x]
  · have hPa : P (ι a).1 := (Finset.mem_filter.mp (ι a).2).2
    have hPb : P (ι b).1 := (Finset.mem_filter.mp (ι b).2).2
    obtain ⟨⟨x', y'⟩, ⟨hpKb, hpKa⟩, l, hlb, hdiff⟩ := hK.2.2.2 (ι.strictMono hab)
    have hx' : x' = x := by
      by_contra hne
      have hpL : (⟨x', y'⟩ : Σ z, W z) ∈ L (F' b) := (hKr_eq_L hPb) ▸ hpKb
      exact hpKa ((hKr_eq_L hPa).symm ▸
        hpL.elim (fun ⟨_, _, heq⟩ ↦ (hne (Sigma.mk.inj_iff.mp heq).1.symm).elim) Or.inr)
    subst hx'; have hy' : y' ∈ F' b \ F' a := ⟨hpKb, hpKa⟩
    by_cases hxl : x' ∈ substBase (K l)
    · have hR_sub : ∀ z ∈ F₀, z ≠ x' → ∀ w ∈ B z, (⟨z, w⟩ : Σ u, W u) ∈ K l := by
        intro z hz hzx w hwB; by_contra hzwKl
        have hmem : (⟨z, w⟩ : Σ u, W u) ∈ K (ι b).1 \ K l :=
          ⟨(hKr_eq_L hPb).symm ▸ Or.inr ⟨hz, hzx, hwB⟩, hzwKl⟩
        rw [hdiff, Set.mem_singleton_iff] at hmem; exact hzx (Sigma.mk.inj_iff.mp hmem).1
      have hF₀_sub : F₀ ⊆ substBase (K l) := fun z hz ↦
        if hzx : z = x' then hzx ▸ hxl
        else let ⟨wz, hwz⟩ := nonempty_of_maximal_isIndepSet (hB z).2
          ⟨⟨z, wz⟩, hR_sub z hz hzx wz hwz, rfl⟩
      have hKl_max := maximal_isIndepSet_subst_iff'.mp (hK.1 l)
      have hBase_l : substBase (K l) = F₀ :=
        Set.Subset.antisymm (hF₀max.2 hKl_max.1.prop hF₀_sub) hF₀_sub
      have hPl : P l := ⟨hBase_l, fun z hz hzx ↦
        Set.Subset.antisymm ((hB z).2.2 (hKl_max.2 z (hBase_l.symm ▸ hz)).prop (hR_sub z hz hzx))
          (hR_sub z hz hzx)⟩
      have hls : l ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ l, hPl⟩
      let c : Fin s.card := ι.symm ⟨l, hls⟩
      have hcb : c < b := by rw [← ι.lt_iff_lt, ι.apply_symm_apply]; exact hlb
      refine ⟨y', hy', c, hcb, ?_⟩
      have hιc : (ι c).1 = l := congrArg Subtype.val (ι.apply_symm_apply ⟨l, hls⟩)
      ext w; simp only [F', hιc, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
      refine ⟨fun hw ↦ ?_, fun hwy ↦ ?_⟩
      · have hmw : (⟨x', w⟩ : Σ z, W z) ∈ K (ι b).1 \ K l := hw
        rw [hdiff, Set.mem_singleton_iff] at hmw; exact eq_of_heq (Sigma.mk.inj_iff.mp hmw).2
      · subst hwy; exact (hdiff ▸ Set.mem_singleton _ : (⟨x', w⟩ : Σ z, W z) ∈ K (ι b).1 \ K l)
    · have hsing : F' b = {y'} :=
        Set.Subset.antisymm (fun w hw ↦ by
          have hmw : (⟨x', w⟩ : Σ z, W z) ∈ K (ι b).1 \ K l := ⟨hw, fun hm ↦ hxl ⟨⟨x', w⟩, hm, rfl⟩⟩
          rw [hdiff, Set.mem_singleton_iff] at hmw
          exact Set.mem_singleton_iff.mpr (eq_of_heq (Sigma.mk.inj_iff.mp hmw).2))
          (Set.singleton_subset_iff.mpr hy'.1)
      refine ⟨y', hy', a, hab, ?_⟩; rw [hsing]; ext w
      simp only [Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hy'.2⟩⟩

/-- If `G.subst H` is shellable and every fiber `W x` is nonempty, then for every edge `{x, y}` of
`G`, either `H x` is complete or `H y` is complete. -/
theorem eq_top_or_eq_top_of_isShellableGraph_subst {V : Type*} {W : V → Type*}
    [∀ x, Nonempty (W x)] {G : SimpleGraph V} {H : ∀ x : V, SimpleGraph (W x)}
    (hSh : IsShellableGraph (G.subst H)) ⦃x y : V⦄ (hadj : G.Adj x y) :
    H x = ⊤ ∨ H y = ⊤ := by
  classical
  by_contra! hnot; obtain ⟨hx_ne, hy_ne⟩ := hnot
  obtain ⟨m, K, hK⟩ := isShellableGraph_iff.mp hSh
  have hex_nontriv : ∀ z : V, H z ≠ ⊤ → ∃ r : Fin m, (substFiberSet (K r) z).Nontrivial := by
    intro z hz_ne
    obtain ⟨u, v, huv, hnadj⟩ : ∃ u v : W z, u ≠ v ∧ ¬ (H z).Adj u v := by
      by_contra! hall; apply hz_ne; ext u v; exact ⟨fun h ↦ h.ne, fun h ↦ hall u v h⟩
    have hind_uv : (H z).IsIndepSet ({u, v} : Set (W z)) := by
      rintro a (rfl | rfl) b (rfl | rfl) hab hadj'
      exacts [hab rfl, hnadj hadj', hnadj hadj'.symm, hab rfl]
    obtain ⟨Fz, hsub_uv, hFz_max⟩ := exists_maximal_isIndepSet hind_uv
    obtain ⟨M, hzM, hM_max⟩ :=
      exists_maximal_isIndepSet (Q := G) (S := {z}) (Set.pairwise_singleton _ _)
    choose B hB using fun w : V ↦ exists_maximal_isIndepSet (Q := H w) (Set.pairwise_empty _)
    obtain ⟨_, hfibz, _, hL_max⟩ :=
      substSingleLift_props (H := H) hM_max (hzM (Set.mem_singleton z)) fun w ↦ (hB w).2
    obtain ⟨r, hr⟩ := hK.2.2.1 _ (hL_max hFz_max)
    exact ⟨r, by rw [hr, hfibz]; exact ⟨u, hsub_uv (Or.inl rfl), v, hsub_uv (Or.inr rfl), huv⟩⟩
  let sx : Finset (Fin m) := Finset.univ.filter fun r ↦ (substFiberSet (K r) x).Nontrivial
  let sy : Finset (Fin m) := Finset.univ.filter fun r ↦ (substFiberSet (K r) y).Nontrivial
  obtain ⟨rx, hrx⟩ := hex_nontriv x hx_ne; obtain ⟨ry, hry⟩ := hex_nontriv y hy_ne
  have hsx_ne : sx.Nonempty := ⟨rx, Finset.mem_filter.mpr ⟨Finset.mem_univ rx, hrx⟩⟩
  have hsy_ne : sy.Nonempty := ⟨ry, Finset.mem_filter.mpr ⟨Finset.mem_univ ry, hry⟩⟩
  let ix : Fin m := sx.min' hsx_ne; let iy : Fin m := sy.min' hsy_ne
  have hix_ne_iy : ix ≠ iy := fun heq ↦ by
    obtain ⟨ux, hux⟩ := (Finset.mem_filter.mp (Finset.min'_mem sx hsx_ne)).2.nonempty
    obtain ⟨uy, huy⟩ := (Finset.mem_filter.mp (Finset.min'_mem sy hsy_ne)).2.nonempty
    exact (maximal_isIndepSet_subst_iff'.mp (hK.1 ix)).1.prop
      ⟨⟨x, ux⟩, hux, rfl⟩ ⟨⟨y, uy⟩, heq ▸ huy, rfl⟩ hadj.ne hadj
  have hno_lt : ∀ (z : V) (s₀ : Finset (Fin m)) (hs₀ : s₀.Nonempty),
      (∀ r : Fin m, r ∈ s₀ ↔ (substFiberSet (K r) z).Nontrivial) →
      ∀ i : Fin m, i < s₀.min' hs₀ → False := by
    intro z s₀ hs₀ hs₀_iff i hi_lt; let iz := s₀.min' hs₀
    obtain ⟨u, hu, v, hv, huv⟩ := (hs₀_iff iz).mp (Finset.min'_mem s₀ hs₀)
    obtain ⟨p, _, l, hl_lt, hdiff⟩ := hK.2.2.2 hi_lt
    obtain ⟨w, hw_iz, hwp⟩ : ∃ w ∈ substFiberSet (K iz) z, (⟨z, w⟩ : Σ q, W q) ≠ p :=
      if hup : (⟨z, u⟩ : Σ q, W q) = p then
        ⟨v, hv, fun hvp ↦ huv (eq_of_heq (Sigma.mk.inj_iff.mp (hup.trans hvp.symm)).2)⟩
      else ⟨u, hu, hup⟩
    have hw_l : w ∈ substFiberSet (K l) z := by
      by_contra hwnl; have hmem : (⟨z, w⟩ : Σ q, W q) ∈ K iz \ K l := ⟨hw_iz, hwnl⟩
      rw [hdiff, Set.mem_singleton_iff] at hmem; exact hwp hmem
    have hFl_max := (maximal_isIndepSet_subst_iff'.mp (hK.1 l)).2 z ⟨⟨z, w⟩, hw_l, rfl⟩
    have hFiz_ind := ((maximal_isIndepSet_subst_iff'.mp (hK.1 iz)).2 z ⟨⟨z, w⟩, hw_iz, rfl⟩).prop
    have hFl_nt : (substFiberSet (K l) z).Nontrivial := by
      rw [← Set.not_subsingleton_iff]; intro hsub
      have heq_fib := hFl_max.2 hFiz_ind fun a ha ↦ hsub ha hw_l ▸ hw_iz
      exact huv (hsub (heq_fib hu) (heq_fib hv))
    exact not_le_of_gt hl_lt (Finset.min'_le s₀ l ((hs₀_iff l).mpr hFl_nt))
  exact (lt_or_gt_of_ne hix_ne_iy).elim
    (hno_lt y sy hsy_ne (fun r ↦ by simp [sy]) ix)
    (hno_lt x sx hsx_ne (fun r ↦ by simp [sx]) iy)

/-- When `G = ⊥` is totally disconnected and every fiber `W x` is nonempty, `G.subst H` is
shellable if and only if `H x` is shellable for every `x : V`. -/
theorem isShellableGraph_subst_iff_of_eq_bot {V : Type*} {W : V → Type*} [Finite V]
    [∀ x, Nonempty (W x)] {G : SimpleGraph V} {H : ∀ x : V, SimpleGraph (W x)} (hG : G = ⊥) :
    IsShellableGraph (G.subst H) ↔ ∀ x : V, IsShellableGraph (H x) := by
  refine ⟨isShellableGraph_of_subst, fun hH ↦ ?_⟩
  subst hG
  have hBotShell : IsGraphShelling (⊥ : SimpleGraph V) (fun _ : Fin 1 ↦ Set.univ) :=
    ⟨fun _ ↦ ⟨fun _ _ _ _ _ hadj ↦ hadj, fun _ _ _ ↦ Set.subset_univ _⟩,
     fun _ _ _ ↦ Subsingleton.elim _ _,
     fun A hA ↦ ⟨0, (Set.eq_univ_iff_forall.mpr fun v ↦
       hA.2 (fun _ _ _ _ _ hadj ↦ hadj) (Set.subset_univ A) (Set.mem_univ v)).symm⟩,
     fun i j hij ↦ absurd hij (by rw [Subsingleton.elim i j]; exact lt_irrefl _)⟩
  exact isShellableGraph_subst_of_graphShelling hH hBotShell fun i j hij ↦
    absurd hij (by rw [Subsingleton.elim i j]; exact lt_irrefl _)

/-- If `G.subst H` is shellable and every fiber `W x` is nonempty, then `{x : V | H x = ⊤}` is a
vertex cover of `G`. -/
theorem isVertexCover_eq_top_of_isShellableGraph_subst {V : Type*} {W : V → Type*}
    [∀ x, Nonempty (W x)] {G : SimpleGraph V} {H : ∀ x : V, SimpleGraph (W x)}
    (hSh : IsShellableGraph (G.subst H)) : G.IsVertexCover {x : V | H x = ⊤} :=
  fun _ _ hadj ↦ eq_top_or_eq_top_of_isShellableGraph_subst hSh hadj

/-- If the number of vertices `x` with `H x = ⊤` is strictly less than `G.vertexCoverNum`, then
`G.subst H` is not shellable. -/
theorem not_isShellableGraph_subst_of_ncard_lt_vertexCoverNum {V : Type*} {W : V → Type*}
    [Finite V] [∀ x, Nonempty (W x)] {G : SimpleGraph V} {H : ∀ x : V, SimpleGraph (W x)}
    (hlt : (({x : V | H x = ⊤}.ncard : ℕ) : ℕ∞) < G.vertexCoverNum) :
    ¬ IsShellableGraph (G.subst H) := by
  intro hSh
  have hvc := (isVertexCover_eq_top_of_isShellableGraph_subst hSh).vertexCoverNum_le
  rw [← Set.coe_ncard_eq_encard] at hvc
  exact not_le_of_gt hlt hvc

end ShellabilityAndVertexCovers

/-! ### 2. Lexicographic Shelling Criterion, Examples, and Cohen–Macaulay Complete Substitutions -/

section LexicographicShellingCriterion

/-- If every fiber `H x` is shellable and `G` admits a shelling `F : Fin m → Set V` in which every
pair `i < j` has `u ∈ F j \ F i` and `l < j` with `F j \ F l = {u}` and `H u = ⊤`, then `G.subst H`
is shellable. -/
theorem isShellableGraph_subst_of_shelling {V : Type*} {W : V → Type*} [Finite V]
    [∀ x, Nonempty (W x)] {G : SimpleGraph V} {H : ∀ x : V, SimpleGraph (W x)}
    (hH : ∀ x : V, IsShellableGraph (H x))
    {m : ℕ} {F : Fin m → Set V} (hF : IsGraphShelling G F)
    (hComp : ∀ ⦃i j : Fin m⦄, i < j →
      ∃ u ∈ F j \ F i, ∃ l : Fin m, l < j ∧ F j \ F l = {u} ∧ H u = ⊤) :
    IsShellableGraph (G.subst H) :=
  isShellableGraph_subst_of_graphShelling hH hF hComp

/-- If every fiber `H x` is complete and `G` is shellable, then `G.subst H` is shellable. -/
theorem isShellableGraph_subst_of_forall_eq_top {V : Type*} {W : V → Type*} [Finite V]
    [∀ x, Finite (W x)] [∀ x, Nonempty (W x)] {G : SimpleGraph V}
    {H : ∀ x : V, SimpleGraph (W x)} (hH : ∀ x : V, H x = ⊤) (hG : IsShellableGraph G) :
    IsShellableGraph (G.subst H) := by
  obtain ⟨m, F, hF⟩ := isShellableGraph_iff.mp hG
  refine isShellableGraph_subst_of_shelling (fun x ↦ hH x ▸ isShellableGraph_top) hF
    fun i j hij ↦ ?_
  obtain ⟨u, hu, l, hlj, hdiff⟩ := hF.2.2.2 hij
  exact ⟨u, hu, l, hlj, hdiff, hH u⟩

/-- If `G = ⊤`, every fiber `H x` is shellable, and at most one vertex `x` has `H x ≠ ⊤`, then
`G.subst H` is shellable. -/
theorem isShellableGraph_subst_of_eq_top_of_subsingleton_ne_top {V : Type*} {W : V → Type*}
    [Finite V] [∀ x, Nonempty (W x)] {G : SimpleGraph V} {H : ∀ x : V, SimpleGraph (W x)}
    (hG : G = ⊤) (hH : ∀ x : V, IsShellableGraph (H x))
    (hSub : {x : V | H x ≠ ⊤}.Subsingleton) : IsShellableGraph (G.subst H) := by
  classical
  rcases isEmpty_or_nonempty V with hEmpty | hNonempty
  · have hbot : G.subst H = ⊥ := Subsingleton.elim _ _; rw [hbot]; exact isShellableGraph_bot _
  · subst hG; let n := Nat.card V; let z0 : Fin n := ⟨0, Nat.card_pos⟩
    let e₀ : Fin n ≃ V := (Finite.equivFin V).symm
    have hex_ord : ∃ e : Fin n ≃ V, ∀ j : Fin n, z0 < j → H (e j) = ⊤ := by
      by_cases hex : ∃ x₀ : V, H x₀ ≠ ⊤
      · obtain ⟨x₀, hx₀⟩ := hex; let e : Fin n ≃ V := (Equiv.swap z0 (e₀.symm x₀)).trans e₀
        refine ⟨e, fun j hj ↦ ?_⟩; have he0 : e z0 = x₀ := by simp [e]
        by_contra hnej; exact (he0 ▸ e.injective.ne hj.ne') (hSub hnej hx₀)
      · push Not at hex; exact ⟨e₀, fun j _ ↦ hex (e₀ j)⟩
    obtain ⟨e, he_top⟩ := hex_ord; let F : Fin n → Set V := fun i ↦ {e i}
    have hdiff_F : ∀ {i j : Fin n}, i < j → F j \ F i = {e j} := fun {i j} hij ↦ by
      have hne : e j ≠ e i := e.injective.ne hij.ne'; ext x
      simp only [F, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun h' ↦ hne (h.symm.trans h')⟩⟩
    have hF : IsGraphShelling (⊤ : SimpleGraph V) F := by
      refine ⟨fun i ↦ ?_, fun i j hij ↦ e.injective (Set.singleton_eq_singleton_iff.mp hij),
        fun A hA ↦ ?_, fun i j hij ↦ ⟨e j, hdiff_F hij ▸ Set.mem_singleton _, i, hij, hdiff_F hij⟩⟩
      · rw [SimpleGraph.maximal_isIndepSet_iff_forall_exists_adj]
        exact ⟨Set.pairwise_singleton _ _, fun w hw ↦
          ⟨e i, Set.mem_singleton _, (SimpleGraph.top_adj _ _).mpr (Ne.symm hw)⟩⟩
      · obtain ⟨a, rfl⟩ := eq_singleton_of_maximal_top hA
        exact ⟨e.symm a, congrArg singleton (e.apply_symm_apply a)⟩
    refine isShellableGraph_subst_of_shelling hH hF fun i j hij ↦ ?_
    have hz0_lt : z0 < j := Fin.lt_def.mpr (Nat.lt_of_le_of_lt (Nat.zero_le _) (Fin.lt_def.mp hij))
    exact ⟨e j, hdiff_F hij ▸ Set.mem_singleton _, i, hij, hdiff_F hij, he_top j hz0_lt⟩

private lemma subsingleton_ne_top_of_card_le {V : Type*} {W : V → Type*} [Finite V]
    {H : ∀ x : V, SimpleGraph (W x)} (hCard : Nat.card V - 1 ≤ {x : V | H x = ⊤}.ncard) :
    {x : V | H x ≠ ⊤}.Subsingleton := by
  intro a ha b hb; by_contra hab; let S : Set V := {x : V | H x = ⊤}
  have hpair : ({a, b} : Set V) ⊆ Sᶜ := fun x hx ↦ hx.elim (fun h ↦ h ▸ ha) (fun h ↦ h ▸ hb)
  have h2 : 2 ≤ Sᶜ.ncard := Set.ncard_pair hab ▸ Set.ncard_le_ncard hpair
  have hsum : S.ncard + Sᶜ.ncard = Nat.card V := by
    rw [← Set.ncard_union_eq disjoint_compl_right, Set.union_compl_self, Set.ncard_univ]
  change Nat.card V - 1 ≤ S.ncard at hCard; omega

/-- Cardinality formulation: if `G = ⊤`, every `H x` is shellable, and at least
`Nat.card V - 1` fibers are complete, then `G.subst H` is shellable. -/
theorem isShellableGraph_subst_of_eq_top_of_card_le {V : Type*} {W : V → Type*} [Finite V]
    [∀ x, Nonempty (W x)] {G : SimpleGraph V} {H : ∀ x : V, SimpleGraph (W x)}
    (hG : G = ⊤) (hH : ∀ x : V, IsShellableGraph (H x))
    (hCard : Nat.card V - 1 ≤ {x : V | H x = ⊤}.ncard) : IsShellableGraph (G.subst H) :=
  isShellableGraph_subst_of_eq_top_of_subsingleton_ne_top hG hH
    (subsingleton_ne_top_of_card_le hCard)

/-- The 5-vertex graph on `Fin 5` with edges `{0, 1}`, `{1, 2}`, and `{2, 3}` (and `4` isolated),
modeling $V = \{a, b, c, d, e\}$ with $E = \{ab, bc, cd\}$. -/
@[expose]
def exampleGraphC : SimpleGraph (Fin 5) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
    (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)
  symm := ⟨fun {i j} h ↦ by revert i j h; decide⟩
  loopless := ⟨fun i h ↦ by revert i h; decide⟩

lemma exampleGraphC_def :
    exampleGraphC.Adj = fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
      (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) := rfl

@[simp, grind =]
lemma exampleGraphC_adj {i j : Fin 5} :
    exampleGraphC.Adj i j ↔ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
      (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) := Iff.rfl

/-- Decidability of adjacency in `exampleGraphC`. -/
instance instDecidableRelExampleGraphCAdj : DecidableRel exampleGraphC.Adj :=
  fun i j ↦ inferInstanceAs (Decidable ((i = 0 ∧ j = 1) ∨ _))

/-- On `exampleGraphC`, if `H 0`, `H 2`, and `H 4` are shellable while `H 1` and `H 3` are
complete, then `exampleGraphC.subst H` is shellable. -/
theorem isShellableGraph_exampleGraphC_subst {W : Fin 5 → Type*} [∀ x, Finite (W x)]
    [∀ x, Nonempty (W x)] {H : ∀ x : Fin 5, SimpleGraph (W x)}
    (h0 : IsShellableGraph (H 0)) (h1 : H 1 = ⊤) (h2 : IsShellableGraph (H 2))
    (h3 : H 3 = ⊤) (h4 : IsShellableGraph (H 4)) :
    IsShellableGraph (exampleGraphC.subst H) := by
  let F₀ : Fin 3 → Finset (Fin 5) | 0 => {0, 2, 4} | 1 => {0, 3, 4} | 2 => {1, 3, 4}
  let F : Fin 3 → Set (Fin 5) := fun i ↦ (F₀ i : Set (Fin 5))
  have hH_all : ∀ x : Fin 5, IsShellableGraph (H x) := fun x ↦ by
    fin_cases x; exacts [h0, h1 ▸ isShellableGraph_top, h2, h3 ▸ isShellableGraph_top, h4]
  have hF_max : ∀ i : Fin 3, Maximal exampleGraphC.IsIndepSet (F i) := fun i ↦ by
    rw [SimpleGraph.maximal_isIndepSet_iff_forall_exists_adj]
    refine ⟨fun a ha b hb hab hadj ↦ ?_, fun w hw ↦ ?_⟩
    · fin_cases i <;> simp only [F, F₀, Finset.mem_coe] at ha hb <;>
        revert a b ha hb hab hadj <;> decide
    · fin_cases i <;> simp only [F, F₀, Finset.mem_coe] at hw ⊢ <;> revert w hw <;> decide
  have hF_inj : Function.Injective F := fun i j hij ↦ by
    have hfin : F₀ i = F₀ j := Finset.coe_injective hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hfin (by decide)
  have hF_surj : ∀ A : Set (Fin 5), Maximal exampleGraphC.IsIndepSet A →
      ∃ i : Fin 3, F i = A := by
    intro A hA; obtain ⟨hAind, hAdom⟩ := SimpleGraph.maximal_isIndepSet_iff_forall_exists_adj.mp hA
    have h4A : (4 : Fin 5) ∈ A := by
      by_contra h4n; obtain ⟨u, -, hu4⟩ := hAdom 4 h4n; revert u hu4; decide
    by_cases h1A : (1 : Fin 5) ∈ A
    · have h0n : (0 : Fin 5) ∉ A := fun h0A ↦ hAind h0A h1A (by decide) (by decide)
      have h2n : (2 : Fin 5) ∉ A := fun h2A ↦ hAind h1A h2A (by decide) (by decide)
      have h3A : (3 : Fin 5) ∈ A := by
        by_contra h3n; obtain ⟨u, huA, hu3⟩ := hAdom 3 h3n
        exact h2n ((by clear huA; revert u hu3; decide : u = 2) ▸ huA)
      exact ⟨2, by ext v; fin_cases v <;> simp [F, F₀, *]⟩
    · have h0A : (0 : Fin 5) ∈ A := by
        by_contra h0n; obtain ⟨u, huA, hu0⟩ := hAdom 0 h0n
        exact h1A ((by clear huA; revert u hu0; decide : u = 1) ▸ huA)
      by_cases h2A : (2 : Fin 5) ∈ A
      · have h3n : (3 : Fin 5) ∉ A := fun h3A ↦ hAind h2A h3A (by decide) (by decide)
        exact ⟨0, by ext v; fin_cases v <;> simp [F, F₀, *]⟩
      · have h3A : (3 : Fin 5) ∈ A := by
          by_contra h3n; obtain ⟨u, huA, hu3⟩ := hAdom 3 h3n
          exact h2A ((by clear huA; revert u hu3; decide : u = 2) ▸ huA)
        exact ⟨1, by ext v; fin_cases v <;> simp [F, F₀, *]⟩
  have hDiff10 : F 1 \ F 0 = {(3 : Fin 5)} := by
    ext v; simp only [F, F₀, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff]; revert v; decide
  have hDiff21 : F 2 \ F 1 = {(1 : Fin 5)} := by
    ext v; simp only [F, F₀, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff]; revert v; decide
  have hExch_comp : ∀ ⦃i j : Fin 3⦄, i < j →
      ∃ u ∈ F j \ F i, ∃ l : Fin 3, l < j ∧ F j \ F l = {u} ∧ H u = ⊤ := by
    intro i j hij; fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (lt_irrefl _)
      | exact absurd hij (by decide)
      | exact ⟨3, hDiff10 ▸ Set.mem_singleton 3, 0, by decide, hDiff10, h3⟩
      | exact ⟨1, ⟨by simp [F, F₀], by simp [F, F₀]⟩, 1, by decide, hDiff21, h1⟩
  have hF_shell : IsGraphShelling exampleGraphC F :=
    ⟨hF_max, hF_inj, hF_surj, fun _ _ hij ↦
      let ⟨u, hu, l, hlj, hdiff, _⟩ := hExch_comp hij; ⟨u, hu, l, hlj, hdiff⟩⟩
  exact isShellableGraph_subst_of_shelling hH_all hF_shell hExch_comp

private lemma isFacet_indepLowerSet_iff' {U : Type*} {Q : SimpleGraph U} {S : Set U} :
    Q.indepLowerSet.IsFacet S ↔ Maximal Q.IsIndepSet S := by
  rw [LowerSet.isFacet_iff_eq, maximal_iff]
  exact and_congr SimpleGraph.mem_indepLowerSet_iff
    (forall_congr' fun _ ↦ imp_congr SimpleGraph.mem_indepLowerSet_iff
      (imp_congr_right fun _ ↦ eq_comm))

private lemma isCohenMacaulayGraph_of_isUnmixedGraph_of_isShellableGraph (K : Type*) [Field K]
    {U : Type*} [Finite U] {Q : SimpleGraph U} (hUnm : IsUnmixedGraph Q)
    (hSh : IsShellableGraph Q) : IsCohenMacaulayGraph K Q := by
  obtain ⟨m, F, hF⟩ := isShellableGraph_iff.mp hSh
  let F' : Fin m → Finset U := fun i ↦ (F i).toFinite.toFinset
  have hcoe : ∀ i : Fin m, (F' i : Set U) = F i := fun i ↦ Set.Finite.coe_toFinset _
  refine isCohenMacaulayGraph_of_pure_facets K (isUnmixedGraph_iff.mp hUnm) ⟨m, F', ?_, ?_, ?_, ?_⟩
  · intro i; rw [hcoe i, isFacet_indepLowerSet_iff']; exact hF.1 i
  · intro i j hij
    exact hF.2.1 ((hcoe i).symm.trans ((congrArg (fun s : Finset U ↦ (s : Set U)) hij).trans
      (hcoe j)))
  · intro A hA
    obtain ⟨i, hi⟩ := hF.2.2.1 (A : Set U) (isFacet_indepLowerSet_iff'.mp hA)
    exact ⟨i, Finset.coe_injective ((hcoe i).trans hi)⟩
  · intro i j hij
    rw [hcoe i, hcoe j]
    obtain ⟨v, hv, l, hlj, hdiff⟩ := hF.2.2.2 hij
    exact ⟨v, hv, l, hlj, by rw [hcoe l]; exact hdiff⟩

/-- If `G = ⊤`, every fiber `H x` is Cohen–Macaulay over `K` and shellable, at most one vertex `x`
has `H x ≠ ⊤`, and all fibers have the same independence number `(H x).indepNum`, then `G.subst H`
is Cohen–Macaulay over `K`. -/
theorem isCohenMacaulayGraph_subst_of_eq_top (K : Type*) [Field K] {V : Type*} {W : V → Type*}
    [Finite V] [∀ x, Finite (W x)] [∀ x, Nonempty (W x)] {G : SimpleGraph V}
    {H : ∀ x : V, SimpleGraph (W x)} (hG : G = ⊤)
    (hCM : ∀ x : V, IsCohenMacaulayGraph K (H x))
    (hSh : ∀ x : V, IsShellableGraph (H x))
    (hComp : {x : V | H x ≠ ⊤}.Subsingleton)
    (hAlpha : ∀ x y : V, (H x).indepNum = (H y).indepNum) :
    IsCohenMacaulayGraph K (G.subst H) := by
  rcases isEmpty_or_nonempty V with hEmpty | hNonempty
  · have hbot : G.subst H = ⊥ := Subsingleton.elim _ _
    rw [hbot]; exact isCohenMacaulayGraph_bot K
  · have hShSubst := isShellableGraph_subst_of_eq_top_of_subsingleton_ne_top hG hSh hComp
    have hUnm : IsUnmixedGraph (G.subst H) := by
      rw [isUnmixedGraph_iff]
      have hcard : ∀ ⦃S : Set (Σ x : V, W x)⦄, Maximal (G.subst H).IsIndepSet S →
          ∃ x : V, S.ncard = (H x).indepNum := by
        intro S hS
        obtain ⟨hSbase, hSfib⟩ := maximal_isIndepSet_subst_iff.mp hS
        obtain ⟨x, hx⟩ := eq_singleton_of_maximal_top (hG ▸ hSbase)
        have hFx_max := hSfib x (hx ▸ Set.mem_singleton x)
        have hS_eq : S = Sigma.mk x '' {w : W x | (⟨x, w⟩ : Σ z, W z) ∈ S} := by
          ext ⟨z, w⟩; refine ⟨fun hzw ↦ ?_, ?_⟩
          · have hzm : z ∈ Sigma.fst '' S := ⟨⟨z, w⟩, hzw, rfl⟩
            rw [hx, Set.mem_singleton_iff] at hzm; subst hzm; exact ⟨w, hzw, rfl⟩
          · rintro ⟨w', hw', heq⟩; cases heq; exact hw'
        exact ⟨x, by
          rw [hS_eq, Set.ncard_image_of_injective _ sigma_mk_injective]
          exact ncard_eq_indepNum_of_isCohenMacaulayGraph (hCM x) hFx_max⟩
      intro S T hS hT
      obtain ⟨x, hx⟩ := hcard hS; obtain ⟨y, hy⟩ := hcard hT; rw [hx, hy, hAlpha x y]
    exact isCohenMacaulayGraph_of_isUnmixedGraph_of_isShellableGraph K hUnm hShSubst

/-- Cardinality wrapper: if `G = ⊤`, every `H x` is Cohen–Macaulay over `K` and
shellable, at least `Nat.card V - 1` fibers are complete, and all `(H x).indepNum` are equal, then
`G.subst H` is Cohen–Macaulay over `K`. -/
theorem isCohenMacaulayGraph_subst_of_eq_top_of_card_le (K : Type*) [Field K] {V : Type*}
    {W : V → Type*} [Finite V] [∀ x, Finite (W x)] [∀ x, Nonempty (W x)]
    {G : SimpleGraph V} {H : ∀ x : V, SimpleGraph (W x)} (hG : G = ⊤)
    (hCM : ∀ x : V, IsCohenMacaulayGraph K (H x))
    (hSh : ∀ x : V, IsShellableGraph (H x))
    (hCard : Nat.card V - 1 ≤ {x : V | H x = ⊤}.ncard)
    (hAlpha : ∀ x y : V, (H x).indepNum = (H y).indepNum) :
    IsCohenMacaulayGraph K (G.subst H) :=
  isCohenMacaulayGraph_subst_of_eq_top K hG hCM hSh (subsingleton_ne_top_of_card_le hCard) hAlpha

end LexicographicShellingCriterion

/-! ### 3. Shedding Vertices of `G.subst H` -/

section SheddingVertices

private lemma closedNeighborSet_subst_subset {V : Type*} {W : V → Type*} {G : SimpleGraph V}
    {H : ∀ z : V, SimpleGraph (W z)} {x : V} {y y' : W x} (hyy' : (H x).Adj y y')
    (hsub : (H x).closedNeighborSet y' ⊆ (H x).closedNeighborSet y) :
    (G.subst H).closedNeighborSet ⟨x, y'⟩ ⊆ (G.subst H).closedNeighborSet ⟨x, y⟩ := by
  rintro ⟨z, w⟩ (heq | hadj')
  · cases heq; exact Or.inr (SimpleGraph.subst_adj_mk_same.mpr hyy')
  · rcases eq_or_ne x z with rfl | hxz
    · rcases hsub (Or.inr (SimpleGraph.subst_adj_mk_same.mp hadj')) with rfl | hyw
      · exact Or.inl rfl
      · exact Or.inr (SimpleGraph.subst_adj_mk_same.mpr hyw)
    · exact Or.inr ((SimpleGraph.subst_adj_mk_of_ne hxz).mpr
        ((SimpleGraph.subst_adj_mk_of_ne hxz).mp hadj'))

/-- If `H x` is `$C_5$-free` and `y` is a shedding vertex of `H x`, then `⟨x, y⟩` is a shedding
vertex of `G.subst H`. -/
theorem isSheddingVertex_subst_of_isCycleFree_five {V : Type*} {W : V → Type*} {G : SimpleGraph V}
    {H : ∀ z : V, SimpleGraph (W z)} {x : V} [Finite (W x)] {y : W x}
    (hC5 : IsCycleFree 5 (H x)) (hy : IsSheddingVertex (H x) y) :
    IsSheddingVertex (G.subst H) ⟨x, y⟩ := by
  obtain ⟨y', hy'N, hy'sub⟩ :=
    exists_closedNeighborSet_subset_of_isSheddingVertex (Set.toFinite _) hC5 hy
  exact isSheddingVertex_of_closedNeighborSet_subset (SimpleGraph.subst_adj_mk_same.mpr hy'N)
    (closedNeighborSet_subst_subset hy'N hy'sub)

/-- If `x` is a shedding vertex of `G` and `y` is a shedding vertex of `H x`, then `⟨x, y⟩` is a
shedding vertex of `G.subst H`. -/
theorem isSheddingVertex_subst_of_isSheddingVertex {V : Type*} {W : V → Type*}
    [∀ z, Nonempty (W z)] {G : SimpleGraph V} {H : ∀ z : V, SimpleGraph (W z)} {x : V} {y : W x}
    (hx : IsSheddingVertex G x) (hy : IsSheddingVertex (H x) y) :
    IsSheddingVertex (G.subst H) ⟨x, y⟩ := by
  rw [isSheddingVertex_iff_exists_adj_of_subtype]; intro M hMmax
  let S : Set (Σ z : V, W z) := Subtype.val '' M
  have hSsub : S ⊆ ((G.subst H).closedNeighborSet ⟨x, y⟩)ᶜ := fun _ ⟨p, _, hp⟩ ↦ hp ▸ p.2
  obtain ⟨hSind, hSdom⟩ := maximal_isIndepSet_induce_iff.mp hMmax
  by_cases hNy : ∃ w : W x, w ∉ (H x).closedNeighborSet y
  · let Sx : Set (W x) := substFiberSet S x
    have hSx_sub : Sx ⊆ ((H x).closedNeighborSet y)ᶜ := fun w hw hm ↦
      hSsub hw (hm.elim (fun h ↦ Or.inl (congrArg (Sigma.mk x) h))
        (fun h ↦ Or.inr (SimpleGraph.subst_adj_mk_same.mpr h)))
    have hSx_img :
        Subtype.val '' ((Subtype.val : ↥((H x).closedNeighborSet y)ᶜ → W x) ⁻¹' Sx) = Sx := by
      rw [Set.image_preimage_eq_iff, Subtype.range_coe]; exact hSx_sub
    have hSx_max : Maximal ((H x).induce ((H x).closedNeighborSet y)ᶜ).IsIndepSet
        ((Subtype.val : ↥((H x).closedNeighborSet y)ᶜ → W x) ⁻¹' Sx) := by
      rw [maximal_isIndepSet_induce_iff, hSx_img]
      refine ⟨(isIndepSet_subst_iff.mp hSind).2 x, fun w hwN hwSx ↦ ?_⟩
      have hxwN : (⟨x, w⟩ : Σ z, W z) ∈ ((G.subst H).closedNeighborSet ⟨x, y⟩)ᶜ := by
        rintro (heq | hadj)
        · cases heq; exact hwN (Or.inl rfl)
        · exact hwN (Or.inr (SimpleGraph.subst_adj_mk_same.mp hadj))
      obtain ⟨⟨z, wz⟩, hzS, hadj⟩ := hSdom ⟨x, w⟩ hxwN hwSx
      rcases eq_or_ne z x with rfl | hzx
      · exact ⟨wz, hzS, SimpleGraph.subst_adj_mk_same.mp hadj⟩
      · exact False.elim (hSsub hzS (Or.inr ((SimpleGraph.subst_adj_mk_of_ne (Ne.symm hzx)).mpr
          ((SimpleGraph.subst_adj_mk_of_ne hzx).mp hadj).symm)))
    obtain ⟨y₀, hy₀N, hy₀no⟩ := isSheddingVertex_iff_maximal.mp hy Sx hSx_sub hSx_max
    refine ⟨⟨x, y₀⟩, SimpleGraph.subst_adj_mk_same.mpr hy₀N, fun ⟨⟨z, wz⟩, hpN⟩ hpM hadj ↦ ?_⟩
    rcases eq_or_ne z x with rfl | hzx
    · exact hy₀no wz ⟨⟨⟨z, wz⟩, hpN⟩, hpM, rfl⟩ (SimpleGraph.subst_adj_mk_same.mp hadj)
    · exact hpN (Or.inr ((SimpleGraph.subst_adj_mk_of_ne (Ne.symm hzx)).mpr
        ((SimpleGraph.subst_adj_mk_of_ne hzx).mp hadj).symm))
  · push Not at hNy
    let S' : Set V := substBase S
    have hS'_sub : S' ⊆ (G.closedNeighborSet x)ᶜ := by
      rintro _ ⟨⟨z, wz⟩, hzS, rfl⟩ hm; apply hSsub hzS
      rcases hm with hzx | hxz
      · subst hzx
        exact (hNy wz).elim (fun h ↦ Or.inl (congrArg (Sigma.mk z) h))
          (fun h ↦ Or.inr (SimpleGraph.subst_adj_mk_same.mpr h))
      · exact Or.inr ((SimpleGraph.subst_adj_mk_of_ne hxz.ne).mpr hxz)
    have hS'_img :
        Subtype.val '' ((Subtype.val : ↥(G.closedNeighborSet x)ᶜ → V) ⁻¹' S') = S' := by
      rw [Set.image_preimage_eq_iff, Subtype.range_coe]; exact hS'_sub
    have hS'_max : Maximal (G.induce (G.closedNeighborSet x)ᶜ).IsIndepSet
        ((Subtype.val : ↥(G.closedNeighborSet x)ᶜ → V) ⁻¹' S') := by
      rw [maximal_isIndepSet_induce_iff, hS'_img]
      refine ⟨(isIndepSet_subst_iff.mp hSind).1, fun z hzN hzS' ↦ ?_⟩
      obtain ⟨wz⟩ := ‹∀ q, Nonempty (W q)› z
      have hzwN : (⟨z, wz⟩ : Σ q, W q) ∈ ((G.subst H).closedNeighborSet ⟨x, y⟩)ᶜ := by
        rintro (heq | hadj)
        · cases heq; exact hzN (Or.inl rfl)
        · rcases eq_or_ne x z with rfl | hxz
          · exact hzN (Or.inl rfl)
          · exact hzN (Or.inr ((SimpleGraph.subst_adj_mk_of_ne hxz).mp hadj))
      obtain ⟨⟨u, wu⟩, huS, hadj⟩ := hSdom ⟨z, wz⟩ hzwN fun hm ↦ hzS' ⟨⟨z, wz⟩, hm, rfl⟩
      have huz : u ≠ z := fun h ↦ hzS' ⟨⟨u, wu⟩, huS, h⟩
      exact ⟨u, ⟨⟨u, wu⟩, huS, rfl⟩, (SimpleGraph.subst_adj_mk_of_ne huz).mp hadj⟩
    obtain ⟨x₀, hx₀N, hx₀no⟩ := isSheddingVertex_iff_maximal.mp hx S' hS'_sub hS'_max
    obtain ⟨y₀⟩ := ‹∀ q, Nonempty (W q)› x₀
    refine ⟨⟨x₀, y₀⟩, (SimpleGraph.subst_adj_mk_of_ne hx₀N.ne).mpr hx₀N,
      fun ⟨⟨u, wu⟩, hpN⟩ hpM hadj ↦ ?_⟩
    have huS' : u ∈ S' := ⟨⟨u, wu⟩, ⟨⟨⟨u, wu⟩, hpN⟩, hpM, rfl⟩, rfl⟩
    have hux₀ : u ≠ x₀ := fun h ↦ hS'_sub huS' (Or.inr (h ▸ hx₀N))
    exact hx₀no u huS' ((SimpleGraph.subst_adj_mk_of_ne hux₀).mp hadj)

/-- If `⟨x, y⟩` is a shedding vertex of `G.subst H`, then either `W x` consists solely of `y`
(`Set.univ = {y}`) or `y` is a shedding vertex of `H x`. -/
theorem isSheddingVertex_subst_imp {V : Type*} {W : V → Type*} {G : SimpleGraph V}
    {H : ∀ z : V, SimpleGraph (W z)} {x : V} {y : W x}
    (hshed : IsSheddingVertex (G.subst H) ⟨x, y⟩) :
    (Set.univ : Set (W x)) = {y} ∨ IsSheddingVertex (H x) y := by
  by_cases huniv : (Set.univ : Set (W x)) = {y}
  · exact Or.inl huniv
  · right; rw [isSheddingVertex_iff_exists_adj_of_subtype]; intro M' hM'max
    let S' : Set (W x) := Subtype.val '' M'
    have hS'sub : S' ⊆ ((H x).closedNeighborSet y)ᶜ := fun _ ⟨w, _, hw⟩ ↦ hw ▸ w.2
    obtain ⟨hS'ind, hS'dom⟩ := maximal_isIndepSet_induce_iff.mp hM'max
    by_cases hS'ne : S'.Nonempty
    · obtain ⟨w₀, hw₀⟩ := hS'ne
      let S : Set (Σ z : V, W z) := Sigma.mk x '' S'
      have hSsub : S ⊆ ((G.subst H).closedNeighborSet ⟨x, y⟩)ᶜ := by
        rintro _ ⟨w, hwS', rfl⟩ (heq | hadj)
        · cases heq; exact hS'sub hwS' (Or.inl rfl)
        · exact hS'sub hwS' (Or.inr (SimpleGraph.subst_adj_mk_same.mp hadj))
      have hSind : (G.subst H).IsIndepSet S := by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab hadj
        exact hS'ind ha hb (fun h ↦ hab (congrArg (Sigma.mk x) h))
          (SimpleGraph.subst_adj_mk_same.mp hadj)
      obtain ⟨M, hSM, hMmax⟩ := exists_maximal_isIndepSet (isIndepSet_induce_preimage hSind)
      obtain ⟨⟨x₀, y₀⟩, hxy₀N, hno⟩ :=
        isSheddingVertex_iff_exists_adj_of_subtype.mp hshed M hMmax
      have hx₀ : x₀ = x := by
        by_contra hne
        have hxx₀ : G.Adj x x₀ := (SimpleGraph.subst_adj_mk_of_ne (Ne.symm hne)).mp hxy₀N
        have hw₀S : (⟨x, w₀⟩ : Σ z, W z) ∈ S := ⟨w₀, hw₀, rfl⟩
        exact hno ⟨⟨x, w₀⟩, hSsub hw₀S⟩ (hSM hw₀S)
          ((SimpleGraph.subst_adj_mk_of_ne (Ne.symm hne)).mpr hxx₀)
      subst hx₀
      refine ⟨y₀, SimpleGraph.subst_adj_mk_same.mp hxy₀N, fun u huM' hadj ↦ ?_⟩
      have huS : (⟨x₀, u.1⟩ : Σ z, W z) ∈ S := ⟨u.1, ⟨u, huM', rfl⟩, rfl⟩
      exact hno ⟨⟨x₀, u.1⟩, hSsub huS⟩ (hSM huS) (SimpleGraph.subst_adj_mk_same.mpr hadj)
    · rw [Set.not_nonempty_iff_eq_empty] at hS'ne
      have hNy_univ : (H x).closedNeighborSet y = Set.univ := by
        ext w; simp only [Set.mem_univ, iff_true]; by_contra hwN
        change ∀ z ∈ ((H x).closedNeighborSet y)ᶜ, z ∉ S' → ∃ u ∈ S', (H x).Adj u z at hS'dom
        rw [hS'ne] at hS'dom; exact (hS'dom w hwN (Set.notMem_empty w)).choose_spec.1
      obtain ⟨y', hy'y⟩ : ∃ y' : W x, y' ≠ y := by
        by_contra! hall
        exact huniv (Set.Subset.antisymm (fun w _ ↦ Set.mem_singleton_iff.mpr (hall w))
          (Set.subset_univ _))
      have hyy' : (H x).Adj y y' := (hNy_univ.symm ▸ Set.mem_univ y').resolve_left hy'y
      refine ⟨y', hyy', fun u huM' _ ↦ ?_⟩
      have huS' : u.1 ∈ S' := ⟨u, huM', rfl⟩; rw [hS'ne] at huS'; exact huS'

/-- Subsingleton variant: if `⟨x, y⟩` is a shedding vertex of `G.subst H`, then either `W x` is a
subsingleton or `y` is a shedding vertex of `H x`. -/
theorem subsingleton_or_isSheddingVertex_of_isSheddingVertex_subst {V : Type*} {W : V → Type*}
    {G : SimpleGraph V} {H : ∀ z : V, SimpleGraph (W z)} {x : V} {y : W x}
    (hshed : IsSheddingVertex (G.subst H) ⟨x, y⟩) :
    Subsingleton (W x) ∨ IsSheddingVertex (H x) y := by
  rcases isSheddingVertex_subst_imp hshed with huniv | hy
  · refine Or.inl ⟨fun a b ↦ ?_⟩
    exact (huniv ▸ Set.mem_univ a : a ∈ ({y} : Set (W x))).trans
      (huniv ▸ Set.mem_univ b : b ∈ ({y} : Set (W x))).symm
  · exact Or.inr hy

end SheddingVertices

/-! ### 4. Vertex Decomposability and Cohen–Macaulayness of `G.subst H` -/

section VertexDecomposability

private def isoSumOfIsEmptyLeft {A B : Type*} [IsEmpty A] (GA : SimpleGraph A)
    (GB : SimpleGraph B) : (GA ⊕g GB) ≃g GB where
  toEquiv := ⟨fun | .inl a => isEmptyElim a | .inr b => b, Sum.inr,
    fun | .inl a => isEmptyElim a | .inr _ => rfl, fun _ ↦ rfl⟩
  map_rel_iff' {x y} := by
    rcases x with a | _; · exact isEmptyElim a
    rcases y with a | _; · exact isEmptyElim a
    simp

private def isoSumOfIsEmptyRight {A B : Type*} [IsEmpty B] (GA : SimpleGraph A)
    (GB : SimpleGraph B) : (GA ⊕g GB) ≃g GA :=
  SimpleGraph.Iso.sumComm.trans (isoSumOfIsEmptyLeft GB GA)

private def isoSumLinkInr {A B : Type*} (GA : SimpleGraph A) (GB : SimpleGraph B) (b : B) :
    ((GA ⊕g GB).induce ((GA ⊕g GB).closedNeighborSet (.inr b))ᶜ) ≃g
      (GA ⊕g GB.induce (GB.closedNeighborSet b)ᶜ) where
  toEquiv :=
    ⟨fun | ⟨.inl a, _⟩ => .inl a
         | ⟨.inr b', hb'⟩ => .inr ⟨b', fun hm ↦ hb' (hm.elim (fun h ↦ Or.inl (congrArg Sum.inr h))
             Or.inr)⟩,
     fun | .inl a => ⟨.inl a, by simp⟩
         | .inr ⟨b', hb'⟩ => ⟨.inr b', fun hm ↦ hb' (hm.elim (fun h ↦ Or.inl (Sum.inr.inj h))
             Or.inr)⟩,
     fun | ⟨.inl _, _⟩ => rfl | ⟨.inr _, _⟩ => rfl,
     fun | .inl _ => rfl | .inr ⟨_, _⟩ => rfl⟩
  map_rel_iff' {x y} := by rcases x with ⟨_ | _, _⟩ <;> rcases y with ⟨_ | _, _⟩ <;> simp

private lemma card_compl_singleton_lt {U : Type*} [Finite U] (u : U) :
    Nat.card ↥({u}ᶜ : Set U) < Nat.card U := by
  classical
  let _ := Fintype.ofFinite U
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_compl_set]
  have h1 : Fintype.card ↥({u} : Set U) = 1 := by simp
  have hpos : 0 < Fintype.card U := Fintype.card_pos_iff.mpr ⟨u⟩; omega

private lemma card_compl_closedNeighborSet_lt {U : Type*} [Finite U] (Q : SimpleGraph U) (u : U) :
    Nat.card ↥(Q.closedNeighborSet u)ᶜ < Nat.card U := by
  classical
  let _ := Fintype.ofFinite U
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_compl_set]
  have hposU : 0 < Fintype.card U := Fintype.card_pos_iff.mpr ⟨u⟩
  have hposN : 0 < Fintype.card ↥(Q.closedNeighborSet u) :=
    Fintype.card_pos_iff.mpr ⟨⟨u, Q.self_mem_closedNeighborSet u⟩⟩; omega

private lemma isVertexDecomposable_of_sum_left_aux :
    ∀ k : ℕ, ∀ {A B : Type*} [Finite B] {GA : SimpleGraph A} {GB : SimpleGraph B},
      Nat.card B = k → IsVertexDecomposable (GA ⊕g GB) → IsVertexDecomposable GA := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro A B _ GA GB hk hsum
    rcases isEmpty_or_nonempty B with hEmpty | ⟨⟨b⟩⟩
    · exact Iso.isVertexDecomposable hsum (isoSumOfIsEmptyRight GA GB)
    · exact ih _ (hk ▸ card_compl_closedNeighborSet_lt GB b) rfl
        (Iso.isVertexDecomposable (hsum.induce_compl_closedNeighborSet (.inr b))
          (isoSumLinkInr GA GB b))

private lemma isVertexDecomposable_of_sum_left {A B : Type*} [Finite B]
    {GA : SimpleGraph A} {GB : SimpleGraph B} (h : IsVertexDecomposable (GA ⊕g GB)) :
    IsVertexDecomposable GA := isVertexDecomposable_of_sum_left_aux (Nat.card B) rfl h

private def isoSubstDelFiber {V : Type*} {W : V → Type*} (G : SimpleGraph V)
    (H : ∀ z : V, SimpleGraph (W z)) (x₀ : V) (y₀ : W x₀) :
    (G.subst H).induce ({(⟨x₀, y₀⟩ : Σ z : V, W z)}ᶜ : Set (Σ z : V, W z)) ≃g
      G.subst (fun z : V ↦ (H z).induce {w : W z | (⟨z, w⟩ : Σ u, W u) ≠ ⟨x₀, y₀⟩}) where
  toEquiv := ⟨fun ⟨⟨z, w⟩, hne⟩ ↦ ⟨z, ⟨w, hne⟩⟩, fun ⟨z, ⟨w, hne⟩⟩ ↦ ⟨⟨z, w⟩, hne⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩
  map_rel_iff' {a b} := by
    rcases a with ⟨⟨z₁, _⟩, _⟩; rcases b with ⟨⟨z₂, _⟩, _⟩
    rcases eq_or_ne z₁ z₂ with rfl | hne <;> simp [SimpleGraph.subst_adj_mk_of_ne, *]

private def isoSubstDelBaseOfSubsingleton {V : Type*} {W : V → Type*} (G : SimpleGraph V)
    (H : ∀ z : V, SimpleGraph (W z)) (x₀ : V) (y₀ : W x₀) [Subsingleton (W x₀)] :
    (G.subst H).induce ({(⟨x₀, y₀⟩ : Σ z : V, W z)}ᶜ : Set (Σ z : V, W z)) ≃g
      (G.induce ({x₀}ᶜ : Set V)).subst (fun z : ↥({x₀}ᶜ : Set V) ↦ H z.1) :=
  let proj : ↥({(⟨x₀, y₀⟩ : Σ z : V, W z)}ᶜ : Set (Σ z : V, W z)) → ↥({x₀}ᶜ : Set V) :=
    fun ⟨⟨z, w⟩, hne⟩ ↦ ⟨z, fun hz : z = x₀ ↦ hne (by
      subst hz; exact congrArg (Sigma.mk z) (Subsingleton.elim w y₀))⟩
  ⟨⟨fun p ↦ ⟨proj p, p.1.2⟩,
    fun ⟨⟨z, hz⟩, w⟩ ↦ ⟨⟨z, w⟩, fun h ↦ hz (congrArg Sigma.fst h)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
   fun {a b} ↦ by
    rcases eq_or_ne a.1.1 b.1.1 with hEq | hne
    · rcases a with ⟨⟨z₁, w₁⟩, _⟩; rcases b with ⟨⟨z₂, w₂⟩, _⟩
      dsimp only at hEq; subst hEq; simp [proj]
    · have hne' : proj a ≠ proj b := fun h ↦ hne (congrArg Subtype.val h)
      rcases a with ⟨⟨z₁, _⟩, _⟩; rcases b with ⟨⟨z₂, _⟩, _⟩; dsimp only at hne
      simp only [Equiv.coe_fn_mk, SimpleGraph.subst_adj_mk_of_ne hne',
        SimpleGraph.subst_adj_mk_of_ne hne, SimpleGraph.induce_adj]; rfl⟩

private def isoSubstLink {V : Type*} [DecidableEq V] {W : V → Type*} (G : SimpleGraph V)
    (H : ∀ z : V, SimpleGraph (W z)) (x₀ : V) (y₀ : W x₀) :
    (G.subst H).induce ((G.subst H).closedNeighborSet ⟨x₀, y₀⟩)ᶜ ≃g
      (((H x₀).induce ((H x₀).closedNeighborSet y₀)ᶜ) ⊕g
        (G.induce (G.closedNeighborSet x₀)ᶜ).subst
          (fun z : ↥(G.closedNeighborSet x₀)ᶜ ↦ H z.1)) where
  toEquiv :=
    ⟨fun ⟨⟨z, w⟩, hN⟩ ↦
      if hz : z = x₀ then
        .inl ⟨hz ▸ w, by
          subst hz; exact fun hm ↦ hN (hm.elim (fun h ↦ h ▸ Or.inl rfl)
            (fun hyw ↦ Or.inr (SimpleGraph.subst_adj_mk_same.mpr hyw)))⟩
      else
        .inr ⟨⟨z, fun hm ↦ hm.elim (fun h ↦ hz h) (fun hxz ↦
          hN (Or.inr ((SimpleGraph.subst_adj_mk_of_ne (Ne.symm hz)).mpr hxz)))⟩, w⟩,
     fun | .inl ⟨w, hwN⟩ => ⟨⟨x₀, w⟩, fun hm ↦ hm.elim (fun h ↦ by cases h; exact hwN (Or.inl rfl))
             (fun hadj ↦ hwN (Or.inr (SimpleGraph.subst_adj_mk_same.mp hadj)))⟩
         | .inr ⟨⟨z, hzN⟩, w⟩ => ⟨⟨z, w⟩, fun hm ↦ hm.elim
             (fun h ↦ by cases h; exact hzN (Or.inl rfl))
             (fun hadj ↦ hzN (Or.inr ((SimpleGraph.subst_adj_mk_of_ne
               (fun h ↦ hzN (Or.inl h.symm))).mp hadj)))⟩,
     fun ⟨⟨z, _⟩, _⟩ ↦ by apply Subtype.ext; by_cases hz : z = x₀; · subst hz; simp
                          simp [hz],
     fun | .inl ⟨_, _⟩ => by simp
         | .inr ⟨⟨z, hzN⟩, _⟩ => by have hz : z ≠ x₀ := fun h ↦ hzN (Or.inl h); simp [hz]⟩
  map_rel_iff' {a b} := by
    rcases a with ⟨⟨z₁, w₁⟩, h₁⟩; rcases b with ⟨⟨z₂, w₂⟩, h₂⟩
    by_cases hz₁ : z₁ = x₀ <;> by_cases hz₂ : z₂ = x₀
    · subst hz₁; subst hz₂; simp
    · subst hz₁; have hne : z₁ ≠ z₂ := fun h ↦ hz₂ h.symm
      have hnadj : ¬ G.Adj z₁ z₂ := fun hadj ↦
        h₂ (Or.inr ((SimpleGraph.subst_adj_mk_of_ne hne).mpr hadj))
      simp [hz₂, SimpleGraph.subst_adj_mk_of_ne hne, hnadj]
    · subst hz₂
      have hnadj : ¬ G.Adj z₁ z₂ := fun hadj ↦
        h₁ (Or.inr ((SimpleGraph.subst_adj_mk_of_ne (Ne.symm hz₁)).mpr hadj.symm))
      simp [hz₁, SimpleGraph.subst_adj_mk_of_ne hz₁, hnadj]
    · rcases eq_or_ne z₁ z₂ with rfl | hne; · simp [hz₁]
      have hne_sub :
          (⟨z₁, fun hm ↦ hm.elim (fun h ↦ hz₁ h) (fun hxz ↦
            h₁ (Or.inr ((SimpleGraph.subst_adj_mk_of_ne (Ne.symm hz₁)).mpr hxz)))⟩ :
            ↥(G.closedNeighborSet x₀)ᶜ) ≠
          ⟨z₂, fun hm ↦ hm.elim (fun h ↦ hz₂ h) (fun hxz ↦
            h₂ (Or.inr ((SimpleGraph.subst_adj_mk_of_ne (Ne.symm hz₂)).mpr hxz)))⟩ :=
        fun h ↦ hne (congrArg Subtype.val h)
      simp [hz₁, hz₂, SimpleGraph.subst_adj_mk_of_ne hne_sub, SimpleGraph.subst_adj_mk_of_ne hne]

private def isoInduceUniv {U : Type*} (Q : SimpleGraph U) : Q.induce (Set.univ : Set U) ≃g Q :=
  ⟨Equiv.Set.univ U, Iff.rfl⟩

private lemma isVertexDecomposable_of_subst_aux :
    ∀ n : ℕ, ∀ {V : Type*} {W : V → Type*} [Finite V] [∀ x, Finite (W x)]
      [∀ x, Nonempty (W x)] {G : SimpleGraph V} {H : ∀ x : V, SimpleGraph (W x)},
      Nat.card (Σ x : V, W x) = n → IsVertexDecomposable (G.subst H) →
      IsVertexDecomposable G ∧ ∀ x : V, IsVertexDecomposable (H x) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V W _ _ hWne G H hn hVD; classical
    generalize hQ : G.subst H = Q at hVD
    cases hVD with
    | of_bot =>
      have hGbot : G = ⊥ := by
        ext x₁ x₂; simp only [SimpleGraph.bot_adj, iff_false]; intro hadj
        obtain ⟨w₁⟩ := hWne x₁; obtain ⟨w₂⟩ := hWne x₂
        have hsub : (G.subst H).Adj ⟨x₁, w₁⟩ ⟨x₂, w₂⟩ :=
          (SimpleGraph.subst_adj_mk_of_ne hadj.ne).mpr hadj
        rw [hQ] at hsub; exact hsub
      have hHbot : ∀ x : V, H x = ⊥ := fun x ↦ by
        ext w₁ w₂; simp only [SimpleGraph.bot_adj, iff_false]; intro hadj
        have hsub : (G.subst H).Adj ⟨x, w₁⟩ ⟨x, w₂⟩ := SimpleGraph.subst_adj_mk_same.mpr hadj
        rw [hQ] at hsub; exact hsub
      exact ⟨hGbot ▸ .of_bot, fun x ↦ hHbot x ▸ .of_bot⟩
    | of_shedding p hshed hdel hlink =>
      subst hQ; rcases p with ⟨x₁, y⟩
      have hdel_lt : Nat.card ↥({(⟨x₁, y⟩ : Σ x : V, W x)}ᶜ : Set (Σ x : V, W x)) < n :=
        hn ▸ card_compl_singleton_lt (⟨x₁, y⟩ : Σ x : V, W x)
      have hlink_lt : Nat.card ↥((G.subst H).closedNeighborSet ⟨x₁, y⟩)ᶜ < n :=
        hn ▸ card_compl_closedNeighborSet_lt (G.subst H) ⟨x₁, y⟩
      by_cases hSub : Subsingleton (W x₁)
      · have hdel_iso := isoSubstDelBaseOfSubsingleton G H x₁ y
        have hcard_del : Nat.card (Σ z : ↥({x₁}ᶜ : Set V), W z.1) < n := by
          rwa [Nat.card_congr hdel_iso.toEquiv.symm]
        obtain ⟨hG_del, hH_other⟩ := ih _ hcard_del rfl (Iso.isVertexDecomposable hdel hdel_iso)
        have hEmpty_fib : IsEmpty ↥((H x₁).closedNeighborSet y)ᶜ :=
          ⟨fun ⟨w, hw⟩ ↦ hw (Or.inl (Subsingleton.elim w y))⟩
        have hlink_iso := (isoSubstLink G H x₁ y).trans
          (isoSumOfIsEmptyLeft ((H x₁).induce ((H x₁).closedNeighborSet y)ᶜ) _)
        have hcard_link : Nat.card (Σ z : ↥(G.closedNeighborSet x₁)ᶜ, W z.1) < n := by
          rwa [Nat.card_congr hlink_iso.toEquiv.symm]
        obtain ⟨hG_link, -⟩ := ih _ hcard_link rfl (Iso.isVertexDecomposable hlink hlink_iso)
        have hshed_G : IsSheddingVertex G x₁ := by
          rw [isSheddingVertex_iff]; intro S hSsub hSind
          let sec : ∀ z : V, W z := fun z ↦ (hWne z).some
          let S' : Set (Σ z : V, W z) := (fun z ↦ (⟨z, sec z⟩ : Σ u, W u)) '' S
          have hS'sub : S' ⊆ ((G.subst H).closedNeighborSet ⟨x₁, y⟩)ᶜ := by
            rintro _ ⟨z, hzS, rfl⟩ (heq | hadj)
            · cases heq; exact hSsub hzS (Or.inl rfl)
            · exact hSsub hzS (Or.inr ((SimpleGraph.subst_adj_mk_of_ne
                (fun h ↦ hSsub hzS (Or.inl h.symm))).mp hadj))
          have hS'ind : (G.subst H).IsIndepSet S' := by
            rintro _ ⟨a, haS, rfl⟩ _ ⟨b, hbS, rfl⟩ hab hadj
            have hab' : a ≠ b := fun h ↦ hab (by subst h; rfl)
            exact hSind haS hbS hab' ((SimpleGraph.subst_adj_mk_of_ne hab').mp hadj)
          obtain ⟨M, hSM, hMmax⟩ := exists_maximal_isIndepSet (isIndepSet_induce_preimage hS'ind)
          obtain ⟨⟨xj, y'⟩, hxjN, hno⟩ :=
            isSheddingVertex_iff_exists_adj_of_subtype.mp hshed M hMmax
          have hxj_ne : x₁ ≠ xj := fun heq ↦ by
            subst heq; exact (H x₁).ne_of_adj (SimpleGraph.subst_adj_mk_same.mp hxjN)
              (Subsingleton.elim y y')
          have hGx₁_xj : G.Adj x₁ xj := (SimpleGraph.subst_adj_mk_of_ne hxj_ne).mp hxjN
          refine ⟨xj, hxj_ne.symm, fun hm ↦ hSsub hm (Or.inr hGx₁_xj), fun u huS hadj_uxj ↦ ?_⟩
          have huS' : (⟨u, sec u⟩ : Σ q, W q) ∈ S' := ⟨u, huS, rfl⟩
          exact hno ⟨⟨u, sec u⟩, hS'sub huS'⟩ (hSM huS')
            ((SimpleGraph.subst_adj_mk_of_ne hadj_uxj.ne).mpr hadj_uxj)
        refine ⟨.of_shedding x₁ hshed_G hG_del hG_link, fun x ↦ ?_⟩
        by_cases hxx₁ : x = x₁
        · subst hxx₁; have hbot : H x = ⊥ := Subsingleton.elim _ _; rw [hbot]; exact .of_bot
        · exact hH_other ⟨x, hxx₁⟩
      · obtain ⟨y', hy'y⟩ : ∃ y' : W x₁, y' ≠ y := by
          obtain ⟨a, b, hab⟩ := not_subsingleton_iff_nontrivial.mp hSub
          exact if hay : a = y then ⟨b, fun h ↦ hab (hay.trans h.symm)⟩ else ⟨a, hay⟩
        let U : ∀ z : V, Set (W z) := fun z ↦ {w : W z | (⟨z, w⟩ : Σ u, W u) ≠ ⟨x₁, y⟩}
        have hUne : ∀ z : V, Nonempty ↥(U z) := fun z ↦
          if hzx₁ : z = x₁ then hzx₁ ▸ ⟨⟨y', fun h ↦ hy'y (eq_of_heq (Sigma.mk.inj_iff.mp h).2)⟩⟩
          else ⟨⟨(hWne z).some, fun h ↦ hzx₁ (Sigma.mk.inj_iff.mp h).1⟩⟩
        have hdel_iso := isoSubstDelFiber G H x₁ y
        have hcard_del : Nat.card (Σ z : V, ↥(U z)) < n := by
          rwa [Nat.card_congr hdel_iso.toEquiv.symm]
        obtain ⟨hG_vd, hH'_vd⟩ := ih _ hcard_del rfl (Iso.isVertexDecomposable hdel hdel_iso)
        have hHx₁_del : IsVertexDecomposable ((H x₁).induce ({y}ᶜ : Set (W x₁))) :=
          Iso.isVertexDecomposable (hH'_vd x₁) (isoInduceOfEq <| by
            ext w; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff]
            exact ⟨fun h heq ↦ h (congrArg (Sigma.mk x₁) heq),
              fun h heq ↦ h (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)⟩)
        have hHx₁_link : IsVertexDecomposable ((H x₁).induce ((H x₁).closedNeighborSet y)ᶜ) :=
          isVertexDecomposable_of_sum_left
            (Iso.isVertexDecomposable hlink (isoSubstLink G H x₁ y))
        have hy_shed :=
          (subsingleton_or_isSheddingVertex_of_isSheddingVertex_subst hshed).resolve_left hSub
        refine ⟨hG_vd, fun z ↦ ?_⟩
        by_cases hzx₁ : z = x₁
        · exact hzx₁ ▸ .of_shedding y hy_shed hHx₁_del hHx₁_link
        · exact Iso.isVertexDecomposable (hH'_vd z)
            ((isoInduceOfEq <| by
              ext w; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
              exact fun h ↦ hzx₁ (Sigma.mk.inj_iff.mp h).1).trans (isoInduceUniv (H z)))

/-- If `G.subst H` is vertex decomposable and every fiber `W x` is nonempty, then `G` is vertex
decomposable and `H x` is vertex decomposable for every `x : V`. -/
theorem isVertexDecomposable_of_subst {V : Type*} {W : V → Type*} [Finite V]
    [∀ x, Finite (W x)] [∀ x, Nonempty (W x)] {G : SimpleGraph V}
    {H : ∀ x : V, SimpleGraph (W x)} (hVD : IsVertexDecomposable (G.subst H)) :
    IsVertexDecomposable G ∧ ∀ x : V, IsVertexDecomposable (H x) :=
  isVertexDecomposable_of_subst_aux (Nat.card (Σ x : V, W x)) rfl hVD

private def isoBotSubstSplit {V : Type*} [DecidableEq V] {W : V → Type*}
    (H : ∀ z : V, SimpleGraph (W z)) (x₀ : V) :
    (⊥ : SimpleGraph V).subst H ≃g
      (H x₀ ⊕g (⊥ : SimpleGraph ↥({x₀}ᶜ : Set V)).subst (fun z ↦ H z.1)) where
  toEquiv :=
    ⟨fun ⟨z, w⟩ ↦ if hz : z = x₀ then .inl (hz ▸ w) else .inr ⟨⟨z, hz⟩, w⟩,
     fun | .inl w => ⟨x₀, w⟩ | .inr ⟨⟨z, _⟩, w⟩ => ⟨z, w⟩,
     fun ⟨z, _⟩ ↦ by by_cases hz : z = x₀; · subst hz; simp
                     simp [hz],
     fun | .inl _ => by simp
         | .inr ⟨⟨z, hz⟩, _⟩ => by have hzx : z ≠ x₀ := hz; simp [hzx]⟩
  map_rel_iff' {a b} := by
    rcases a with ⟨z₁, _⟩; rcases b with ⟨z₂, _⟩
    by_cases hz₁ : z₁ = x₀ <;> by_cases hz₂ : z₂ = x₀
    · subst hz₁; subst hz₂; simp
    · subst hz₁; have hne : z₁ ≠ z₂ := fun h ↦ hz₂ h.symm
      simp [hz₂, SimpleGraph.subst_adj_mk_of_ne hne]
    · subst hz₂; simp [hz₁, SimpleGraph.subst_adj_mk_of_ne hz₁]
    · rcases eq_or_ne z₁ z₂ with rfl | hne; · simp [hz₁]
      have hne_sub : (⟨z₁, hz₁⟩ : ↥({x₀}ᶜ : Set V)) ≠ ⟨z₂, hz₂⟩ :=
        fun h ↦ hne (congrArg Subtype.val h)
      simp [hz₁, hz₂, SimpleGraph.subst_adj_mk_of_ne hne_sub, SimpleGraph.subst_adj_mk_of_ne hne]

private lemma isVertexDecomposable_bot_subst_aux :
    ∀ k : ℕ, ∀ {V : Type*} {W : V → Type*} [Finite V] (H : ∀ x : V, SimpleGraph (W x)),
      Nat.card V = k → (∀ x : V, IsVertexDecomposable (H x)) →
      IsVertexDecomposable ((⊥ : SimpleGraph V).subst H) := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro V W _ H hk hH; classical
    rcases isEmpty_or_nonempty V with hEmpty | ⟨⟨x₀⟩⟩
    · have hbot : (⊥ : SimpleGraph V).subst H = ⊥ := Subsingleton.elim _ _; rw [hbot]; exact .of_bot
    · have hlt : Nat.card ↥({x₀}ᶜ : Set V) < k := hk ▸ card_compl_singleton_lt x₀
      have hrest := ih _ hlt (fun z : ↥({x₀}ᶜ : Set V) ↦ H z.1) rfl fun z ↦ hH z.1
      exact Iso.isVertexDecomposable ((hH x₀).sum hrest) (isoBotSubstSplit H x₀).symm

/-- When `G = ⊥` is totally disconnected and every fiber `W x` is nonempty, `H x` is vertex
decomposable for every `x : V` if and only if `G.subst H` is vertex decomposable. -/
theorem isVertexDecomposable_subst_iff_of_eq_bot {V : Type*} {W : V → Type*} [Finite V]
    [∀ x, Finite (W x)] [∀ x, Nonempty (W x)] {G : SimpleGraph V}
    {H : ∀ x : V, SimpleGraph (W x)} (hG : G = ⊥) :
    (∀ x : V, IsVertexDecomposable (H x)) ↔ IsVertexDecomposable (G.subst H) :=
  ⟨fun hH ↦ hG ▸ isVertexDecomposable_bot_subst_aux (Nat.card V) H rfl hH,
   fun hVD ↦ (isVertexDecomposable_of_subst hVD).2⟩

private lemma isVertexDecomposable_subst_of_forall_eq_top_aux :
    ∀ n : ℕ, ∀ {V : Type*} {W : V → Type*} [Finite V] [∀ x, Finite (W x)]
      [∀ x, Nonempty (W x)] {G : SimpleGraph V} {H : ∀ x : V, SimpleGraph (W x)},
      Nat.card (Σ x : V, W x) = n → (∀ x : V, H x = ⊤) →
      IsVertexDecomposable G → IsVertexDecomposable (G.subst H) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V W _ _ hWne G H hn hH hG; classical
    cases hG with
    | of_bot =>
      exact (isVertexDecomposable_subst_iff_of_eq_bot rfl).mp fun x ↦
        hH x ▸ isVertexDecomposable_top
    | of_shedding x₀ hx₀ hdel hlink =>
      obtain ⟨y₀⟩ := hWne x₀
      have hEmpty_fib : IsEmpty ↥((H x₀).closedNeighborSet y₀)ᶜ := ⟨fun ⟨w, hw⟩ ↦ hw (by
        by_cases hwy : w = y₀
        · exact Or.inl hwy
        · exact Or.inr (hH x₀ ▸ (SimpleGraph.top_adj y₀ w).mpr (Ne.symm hwy)))⟩
      have hlink_iso := (isoSubstLink G H x₀ y₀).trans
        (isoSumOfIsEmptyLeft ((H x₀).induce ((H x₀).closedNeighborSet y₀)ᶜ) _)
      have hcard_link : Nat.card (Σ z : ↥(G.closedNeighborSet x₀)ᶜ, W z.1) < n := by
        rw [Nat.card_congr hlink_iso.toEquiv.symm, ← hn]
        exact card_compl_closedNeighborSet_lt (G.subst H) ⟨x₀, y₀⟩
      have hlink_vd := Iso.isVertexDecomposable
        (ih _ hcard_link rfl (fun z ↦ hH z.1) hlink) hlink_iso.symm
      by_cases hSub : Subsingleton (W x₀)
      · have hshed : IsSheddingVertex (G.subst H) ⟨x₀, y₀⟩ := by
          rw [isSheddingVertex_iff]; intro S hSsub hSind
          let S_base : Set V := substBase S
          have hSb_sub : S_base ⊆ (G.closedNeighborSet x₀)ᶜ := by
            rintro _ ⟨⟨z, wz⟩, hzS, rfl⟩ hm; apply hSsub hzS
            rcases hm with hzx | hxz
            · subst hzx; exact Or.inl (congrArg (Sigma.mk z) (Subsingleton.elim wz y₀))
            · exact Or.inr ((SimpleGraph.subst_adj_mk_of_ne hxz.ne).mpr hxz)
          obtain ⟨w, hwx₀, hwSb, hno⟩ :=
            isSheddingVertex_iff.mp hx₀ S_base hSb_sub (isIndepSet_subst_iff.mp hSind).1
          obtain ⟨yw⟩ := hWne w
          refine ⟨⟨w, yw⟩, fun h ↦ hwx₀ (Sigma.mk.inj_iff.mp h).1,
            fun hm ↦ hwSb ⟨⟨w, yw⟩, hm, rfl⟩, fun ⟨u, yu⟩ huS hadj ↦ ?_⟩
          have huw : u ≠ w := fun h ↦ hwSb ⟨⟨u, yu⟩, huS, h⟩
          exact hno u ⟨⟨u, yu⟩, huS, rfl⟩ ((SimpleGraph.subst_adj_mk_of_ne huw).mp hadj)
        have hdel_iso := isoSubstDelBaseOfSubsingleton G H x₀ y₀
        have hcard_del : Nat.card (Σ z : ↥({x₀}ᶜ : Set V), W z.1) < n := by
          rw [Nat.card_congr hdel_iso.toEquiv.symm, ← hn]
          exact card_compl_singleton_lt (⟨x₀, y₀⟩ : Σ x : V, W x)
        have hdel_vd := Iso.isVertexDecomposable
          (ih _ hcard_del rfl (fun z ↦ hH z.1) hdel) hdel_iso.symm
        exact .of_shedding ⟨x₀, y₀⟩ hshed hdel_vd hlink_vd
      · obtain ⟨y₁, hy₁⟩ : ∃ y₁ : W x₀, y₁ ≠ y₀ := by
          obtain ⟨a, b, hab⟩ := not_subsingleton_iff_nontrivial.mp hSub
          exact if hay : a = y₀ then ⟨b, fun h ↦ hab (hay.trans h.symm)⟩ else ⟨a, hay⟩
        have hyy₁ : (H x₀).Adj y₀ y₁ := hH x₀ ▸ (SimpleGraph.top_adj y₀ y₁).mpr (Ne.symm hy₁)
        have hshed : IsSheddingVertex (G.subst H) ⟨x₀, y₀⟩ :=
          isSheddingVertex_of_closedNeighborSet_subset
            (SimpleGraph.subst_adj_mk_same.mpr hyy₁)
            (closedNeighborSet_subst_subset hyy₁ fun w _ ↦
              if hwy : w = y₀ then Or.inl hwy
              else Or.inr (hH x₀ ▸ (SimpleGraph.top_adj y₀ w).mpr (Ne.symm hwy)))
        let U : ∀ z : V, Set (W z) := fun z ↦ {w : W z | (⟨z, w⟩ : Σ u, W u) ≠ ⟨x₀, y₀⟩}
        have hUne : ∀ z : V, Nonempty ↥(U z) := fun z ↦ by
          by_cases hzx₀ : z = x₀
          · subst hzx₀; exact ⟨⟨y₁, fun h ↦ hy₁ (eq_of_heq (Sigma.mk.inj_iff.mp h).2)⟩⟩
          · obtain ⟨wz⟩ := hWne z; exact ⟨⟨wz, fun h ↦ hzx₀ (Sigma.mk.inj_iff.mp h).1⟩⟩
        have hH'_top : ∀ z : V, (H z).induce (U z) = ⊤ := fun z ↦ by
          ext ⟨a, _⟩ ⟨b, _⟩; rw [hH z]; simp [Subtype.ext_iff]
        have hdel_iso := isoSubstDelFiber G H x₀ y₀
        have hcard_del : Nat.card (Σ z : V, ↥(U z)) < n := by
          rw [Nat.card_congr hdel_iso.toEquiv.symm, ← hn]
          exact card_compl_singleton_lt (⟨x₀, y₀⟩ : Σ x : V, W x)
        have hdel_vd := Iso.isVertexDecomposable
          (ih _ hcard_del rfl hH'_top (.of_shedding x₀ hx₀ hdel hlink)) hdel_iso.symm
        exact .of_shedding ⟨x₀, y₀⟩ hshed hdel_vd hlink_vd

/-- If every fiber `H x` is complete (`H x = ⊤`) and nonempty, then `G.subst H` is vertex
decomposable if and only if `G` is vertex decomposable. -/
theorem isVertexDecomposable_subst_iff_of_forall_eq_top {V : Type*} {W : V → Type*} [Finite V]
    [∀ x, Finite (W x)] [∀ x, Nonempty (W x)] {G : SimpleGraph V}
    {H : ∀ x : V, SimpleGraph (W x)} (hH : ∀ x : V, H x = ⊤) :
    IsVertexDecomposable (G.subst H) ↔ IsVertexDecomposable G :=
  ⟨fun hVD ↦ (isVertexDecomposable_of_subst hVD).1,
   isVertexDecomposable_subst_of_forall_eq_top_aux (Nat.card (Σ x : V, W x)) rfl hH⟩

/-- If `G` is not totally disconnected (`G ≠ ⊥`), every fiber `W x` is nonempty, and `G.subst H` is
vertex decomposable, then `H x = ⊤` for at least one vertex `x : V`. -/
theorem exists_eq_top_of_isVertexDecomposable_subst {V : Type*} {W : V → Type*}
    [∀ x, Nonempty (W x)] {G : SimpleGraph V} {H : ∀ x : V, SimpleGraph (W x)}
    (hG : G ≠ ⊥) (hVD : IsVertexDecomposable (G.subst H)) : ∃ x : V, H x = ⊤ := by
  have hex_edge : ∃ x y : V, G.Adj x y := by
    by_contra! hall; exact hG (SimpleGraph.eq_bot_iff_forall_not_adj.mpr hall)
  obtain ⟨x, y, hadj⟩ := hex_edge
  exact (eq_top_or_eq_top_of_isShellableGraph_subst hVD.isShellableGraph hadj).elim
    (fun hx ↦ ⟨x, hx⟩) (fun hy ↦ ⟨y, hy⟩)

/-- If `G.subst H` is both vertex decomposable and Cohen–Macaulay over a field `K` (with nonempty
finite fibers `W x`), then every fiber `H x` is Cohen–Macaulay over `K`. -/
theorem isCohenMacaulayGraph_of_subst {K : Type*} [Field K] {V : Type*} {W : V → Type*}
    [Finite V] [∀ x, Finite (W x)] [∀ x, Nonempty (W x)] {G : SimpleGraph V}
    {H : ∀ x : V, SimpleGraph (W x)} (hVD : IsVertexDecomposable (G.subst H))
    (hCM : IsCohenMacaulayGraph K (G.subst H)) (x : V) : IsCohenMacaulayGraph K (H x) := by
  classical
  have hSh_x := ((isVertexDecomposable_of_subst hVD).2 x).isShellableGraph
  obtain ⟨F₀, hxF₀sub, hF₀max⟩ :=
    exists_maximal_isIndepSet (Q := G) (S := {x}) (Set.pairwise_singleton _ _)
  choose B hB using fun z : V ↦ exists_maximal_isIndepSet (Q := H z) (Set.pairwise_empty _)
  obtain ⟨_, _, _, hL_max⟩ :=
    substSingleLift_props (H := H) hF₀max (hxF₀sub (Set.mem_singleton x)) fun z ↦ (hB z).2
  let R : Set (Σ z : V, W z) := {p : Σ z : V, W z | p.1 ∈ F₀ ∧ p.1 ≠ x ∧ p.2 ∈ B p.1}
  have hL_ncard : ∀ A : Set (W x), (substSingleLift F₀ x B A).ncard = A.ncard + R.ncard := by
    intro A
    have hdisj : Disjoint (Sigma.mk x '' A) R :=
      Set.disjoint_left.mpr fun _ ⟨_, _, heq⟩ hR ↦ hR.2.1 (heq ▸ rfl)
    rw [Set.ncard_union_eq hdisj, Set.ncard_image_of_injective _ sigma_mk_injective]
  have hUnm : IsUnmixedGraph (H x) := by
    rw [isUnmixedGraph_iff]; intro A₁ A₂ hA₁ hA₂
    have hEq := ncard_eq_ncard_of_isCohenMacaulayGraph hCM (hL_max hA₁) (hL_max hA₂)
    rw [hL_ncard A₁, hL_ncard A₂] at hEq; omega
  exact isCohenMacaulayGraph_of_isUnmixedGraph_of_isShellableGraph K hUnm hSh_x

end VertexDecomposability

end Papers.arxiv_2306_07354

end
