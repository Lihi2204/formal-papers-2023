module

/- Source paper attribution (adapted work):
   Adapted from: Ruth Raistrick, "Dependence of the coarse wiring profile on the choice of
   parameter", arXiv:2311.08436 (v1), https://arxiv.org/abs/2311.08436. Copyright (c) 2023 Ruth
   Raistrick, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original author is implied.
-/

public import Papers.arxiv_2311_08436.Defs

import Mathlib.Tactic.Positivity

/-!
# Upper Bounds for $f(n)$-Wirings

This module formalizes the Section 4 upper-bound results for coarse wirings between the subdivided
grid unions $X = \bigsqcup_{n=1}^\infty X_n$ and $Y = \bigsqcup_{n=1}^\infty Y_n$:

1. **Subdivision $1$-wiring**: an explicit coarse $1$-wiring `subdivisionWiring` from $X_n$ into
   $Y_n$ of volume at most $\mathrm{vol}_Y(n)$, yielding a coarse $1$-wiring into $Y$ for every
   subgraph of $X_n$.
2. **Coarse $f(n)$-wiring upper bound**: for any parameter function $f$ and any $n \in \mathbb{N}_+$
   with $f(n) \ge 2$ (equivalently $n \ne 1$), every finite subgraph of $X$ with at most
   $\mathrm{vol}_X(n)$ vertices admits a coarse $f(n)$-wiring into $Y$ of volume at most
   $2\,\mathrm{vol}_X(n)$, by decomposing across components $m < n$ (subdivision $1$-wirings),
   $m = n$ (horizontal collapse), and $m > n$ (missing-residue injective embeddings), so
   $\mathrm{wir}^{f(n)}_{X \to Y}(\mathrm{vol}_X(n)) \le 2\,\mathrm{vol}_X(n)$.
3. **Finiteness of wiring profiles**: for every $k \ge 1$ and $N \in \mathbb{N}$,
   $\mathrm{wir}^k_{X \to Y}(N) < \infty$.

## Main declarations

- `Papers.arxiv_2311_08436.subdivisionWiring`,
  `Papers.arxiv_2311_08436.subdivisionWiring_isCoarse_one`,
  `Papers.arxiv_2311_08436.subdivisionWiring_volume_le`,
  `Papers.arxiv_2311_08436.exists_one_wiring_subgraph_graphXn`:
  explicit subdivision coarse $1$-wiring from $X_n$ into $Y_n$ and subgraph wirings into $Y$.
- `Papers.arxiv_2311_08436.exists_coarse_wiring_of_ncard_le_volX`,
  `Papers.arxiv_2311_08436.exists_coarse_wiring_of_ncard_le_volX_of_ne_one`,
  `Papers.arxiv_2311_08436.wiringProfile_apply_volX_le`,
  `Papers.arxiv_2311_08436.wiringProfile_apply_volX_le_of_ne_one`:
  linear upper bound $2\,\mathrm{vol}_X(n)$ on coarse $f(n)$-wirings and the wiring profile.
- `Papers.arxiv_2311_08436.wiringProfile_graphX_graphY_ne_top`,
  `Papers.arxiv_2311_08436.exists_wiringProfile_graphX_graphY_eq_natCast`:
  finiteness of $\mathrm{wir}^k_{X \to Y}(N)$ for all $k \ge 1$ and $N \in \mathbb{N}$.

## Source correspondence

- `main.tex` (`arXiv:2311.08436v1`):
  - Section 4 (Lemma 4.1, lines 231–235): `subdivisionWiring`,
    `subdivisionWiring_isCoarse_one`, `subdivisionWiring_volume_le`,
    `exists_one_wiring_subgraph_graphXn`.
  - Section 4 (upper-bound lemma, lines 239–300): `exists_coarse_wiring_of_ncard_le_volX`,
    `exists_coarse_wiring_of_ncard_le_volX_of_ne_one`, `wiringProfile_apply_volX_le`,
    `wiringProfile_apply_volX_le_of_ne_one`, `wiringProfile_graphX_graphY_ne_top`,
    `exists_wiringProfile_graphX_graphY_eq_natCast`.
-/

@[expose] public section

open SimpleGraph

namespace Papers.arxiv_2311_08436

/-! ### 1. Wiring Functoriality and Component Assembly -/

section Assembly

private noncomputable def orientWalk {V W : Type*} {Γ : SimpleGraph V} {Z : SimpleGraph W}
    (g : SimpleGraph.Wiring Γ Z) {a b : V} (hab : Γ.Adj a b) :
    Z.Walk (g.vertexMap a) (g.vertexMap b) := by
  classical
  let e : Γ.edgeSet := ⟨s(a, b), Γ.mem_edgeSet.mpr hab⟩
  exact if h : SimpleGraph.edgeFst Γ e = a ∧ SimpleGraph.edgeSnd Γ e = b then
    (g.edgeWalk e).copy (congrArg g.vertexMap h.1) (congrArg g.vertexMap h.2)
  else
    have h' : SimpleGraph.edgeFst Γ e = b ∧ SimpleGraph.edgeSnd Γ e = a := by
      have hrel := Sym2.eq_iff.mp (SimpleGraph.mk_edgeFst_edgeSnd Γ e)
      exact hrel.resolve_left h
    (g.edgeWalk e).reverse.copy (congrArg g.vertexMap h'.2) (congrArg g.vertexMap h'.1)

private lemma mem_support_orientWalk {V W : Type*} {Γ : SimpleGraph V} {Z : SimpleGraph W}
    (g : SimpleGraph.Wiring Γ Z) {a b : V} (hab : Γ.Adj a b) {z : W}
    (hz : z ∈ (orientWalk g hab).support) :
    z ∈ (g.edgeWalk ⟨s(a, b), Γ.mem_edgeSet.mpr hab⟩).support := by
  classical
  dsimp only [orientWalk] at hz
  split_ifs at hz with h <;> simpa using hz

private lemma mem_edges_orientWalk {V W : Type*} {Γ : SimpleGraph V} {Z : SimpleGraph W}
    (g : SimpleGraph.Wiring Γ Z) {a b : V} (hab : Γ.Adj a b) {eZ : Sym2 W}
    (heZ : eZ ∈ (orientWalk g hab).edges) :
    eZ ∈ (g.edgeWalk ⟨s(a, b), Γ.mem_edgeSet.mpr hab⟩).edges := by
  classical
  dsimp only [orientWalk] at heZ
  split_ifs at heZ with h <;> simpa using heZ

private noncomputable def wiringPrecompHom {U V W : Type*}
    {Γ' : SimpleGraph U} {Γ : SimpleGraph V} {Z : SimpleGraph W}
    (φ : Γ' →g Γ) (g : SimpleGraph.Wiring Γ Z) : SimpleGraph.Wiring Γ' Z where
  vertexMap u := g.vertexMap (φ u)
  edgeWalk e := orientWalk g (φ.map_rel (SimpleGraph.edgeFst_adj_edgeSnd Γ' e))

private lemma wiringPrecompHom_isCoarse {U V W : Type*}
    {Γ' : SimpleGraph U} {Γ : SimpleGraph V} {Z : SimpleGraph W}
    {φ : Γ' →g Γ} (hφ : Function.Injective φ) {k : ℕ} {g : SimpleGraph.Wiring Γ Z}
    (hg : g.IsCoarse k) : (wiringPrecompHom φ g).IsCoarse k := by
  rw [SimpleGraph.Wiring.isCoarse_iff] at hg ⊢
  refine ⟨fun w ↦ ?_, fun e' ↦ ?_⟩
  · have hsub : φ '' ((wiringPrecompHom φ g).vertexMap ⁻¹' {w}) ⊆ g.vertexMap ⁻¹' {w} := by
      rintro v ⟨u, hu, rfl⟩
      exact hu
    exact (hφ.encard_image _).symm.trans_le ((Set.encard_le_encard hsub).trans (hg.1 w))
  · let mapE : Γ'.edgeSet → Γ.edgeSet := fun e ↦
      ⟨s(φ (SimpleGraph.edgeFst Γ' e), φ (SimpleGraph.edgeSnd Γ' e)),
        Γ.mem_edgeSet.mpr (φ.map_rel (SimpleGraph.edgeFst_adj_edgeSnd Γ' e))⟩
    have hmapE_inj : Function.Injective mapE := by
      intro e₁ e₂ heq
      apply Subtype.ext
      have h1 : e₁.1.map φ = e₂.1.map φ := by
        rw [← SimpleGraph.mk_edgeFst_edgeSnd Γ' e₁, ← SimpleGraph.mk_edgeFst_edgeSnd Γ' e₂]
        exact congrArg Subtype.val heq
      exact (Sym2.map.injective hφ) h1
    have hsub : mapE '' {e : Γ'.edgeSet | e' ∈ ((wiringPrecompHom φ g).edgeWalk e).edges} ⊆
        {e₁ : Γ.edgeSet | e' ∈ (g.edgeWalk e₁).edges} := by
      rintro e₁ ⟨e, he, rfl⟩
      dsimp only [wiringPrecompHom] at he
      exact mem_edges_orientWalk g (φ.map_rel (SimpleGraph.edgeFst_adj_edgeSnd Γ' e)) he
    exact (hmapE_inj.encard_image _).symm.trans_le ((Set.encard_le_encard hsub).trans (hg.2 e'))

private lemma wiringPrecompHom_volume_le {U V W : Type*}
    {Γ' : SimpleGraph U} {Γ : SimpleGraph V} {Z : SimpleGraph W}
    (φ : Γ' →g Γ) (g : SimpleGraph.Wiring Γ Z) (hgfin : g.imageVerts.Finite) :
    (wiringPrecompHom φ g).volume ≤ g.volume := by
  have hsub : (wiringPrecompHom φ g).imageVerts ⊆ g.imageVerts := by
    intro w hw
    rcases SimpleGraph.Wiring.mem_imageVerts_iff.mp hw with ⟨u, rfl⟩ | ⟨e, he⟩
    · exact g.vertexMap_mem_imageVerts (φ u)
    · dsimp only [wiringPrecompHom] at he
      exact SimpleGraph.Wiring.mem_imageVerts_iff.mpr
        (Or.inr ⟨_, mem_support_orientWalk g (φ.map_rel (SimpleGraph.edgeFst_adj_edgeSnd Γ' e)) he⟩)
  rw [SimpleGraph.Wiring.volume_def, SimpleGraph.Wiring.volume_def]
  exact Set.ncard_le_ncard hsub hgfin

private noncomputable def wiringPostcompHom {U V W : Type*}
    {Γ : SimpleGraph U} {Y : SimpleGraph V} {Z : SimpleGraph W}
    (ψ : Y →g Z) (g : SimpleGraph.Wiring Γ Y) : SimpleGraph.Wiring Γ Z where
  vertexMap u := ψ (g.vertexMap u)
  edgeWalk e := (g.edgeWalk e).map ψ

private lemma wiringPostcompHom_isCoarse {U V W : Type*}
    {Γ : SimpleGraph U} {Y : SimpleGraph V} {Z : SimpleGraph W}
    {ψ : Y →g Z} (hψ : Function.Injective ψ) {k : ℕ} {g : SimpleGraph.Wiring Γ Y}
    (hg : g.IsCoarse k) : (wiringPostcompHom ψ g).IsCoarse k := by
  rw [SimpleGraph.Wiring.isCoarse_iff] at hg ⊢
  refine ⟨fun z ↦ ?_, fun eZ ↦ ?_⟩
  · by_cases hz : ∃ y : V, ψ y = z
    · obtain ⟨y, rfl⟩ := hz
      have hsub : (wiringPostcompHom ψ g).vertexMap ⁻¹' {ψ y} ⊆ g.vertexMap ⁻¹' {y} :=
        fun _ hu ↦ hψ hu
      exact (Set.encard_le_encard hsub).trans (hg.1 y)
    · have hemp : (wiringPostcompHom ψ g).vertexMap ⁻¹' {z} = ∅ := by
        ext u
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        exact fun hu ↦ hz ⟨g.vertexMap u, hu⟩
      rw [hemp, Set.encard_empty]
      exact bot_le
  · by_cases he : ∃ eY : Sym2 V, eY.map ψ = eZ
    · obtain ⟨eY, rfl⟩ := he
      have hsub : {e : Γ.edgeSet | eY.map ψ ∈ ((wiringPostcompHom ψ g).edgeWalk e).edges} ⊆
          {e : Γ.edgeSet | eY ∈ (g.edgeWalk e).edges} := by
        intro e heMem
        simp only [Set.mem_ofPred_eq, wiringPostcompHom, Walk.edges_map, List.mem_map] at heMem
        obtain ⟨eY', heY', heq⟩ := heMem
        exact (Sym2.map.injective hψ heq) ▸ heY'
      exact (Set.encard_le_encard hsub).trans (hg.2 eY)
    · have hemp : {e : Γ.edgeSet | eZ ∈ ((wiringPostcompHom ψ g).edgeWalk e).edges} = ∅ := by
        ext e
        simp only [Set.mem_ofPred_eq, wiringPostcompHom, Walk.edges_map, List.mem_map,
          Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        exact fun eY _ heq ↦ he ⟨eY, heq⟩
      rw [hemp, Set.encard_empty]
      exact bot_le

private lemma wiringPostcompHom_volume_le {U V W : Type*}
    {Γ : SimpleGraph U} {Y : SimpleGraph V} {Z : SimpleGraph W}
    (ψ : Y →g Z) (g : SimpleGraph.Wiring Γ Y) (hgfin : g.imageVerts.Finite) :
    (wiringPostcompHom ψ g).volume ≤ g.volume := by
  have hsub : (wiringPostcompHom ψ g).imageVerts ⊆ ψ '' g.imageVerts := by
    intro z hz
    rcases SimpleGraph.Wiring.mem_imageVerts_iff.mp hz with ⟨u, rfl⟩ | ⟨e, he⟩
    · exact ⟨g.vertexMap u, g.vertexMap_mem_imageVerts u, rfl⟩
    · simp only [wiringPostcompHom, Walk.support_map, List.mem_map] at he
      obtain ⟨y, hy, rfl⟩ := he
      exact ⟨y, SimpleGraph.Wiring.mem_imageVerts_iff.mpr (Or.inr ⟨e, hy⟩), rfl⟩
  rw [SimpleGraph.Wiring.volume_def, SimpleGraph.Wiring.volume_def]
  exact (Set.ncard_le_ncard hsub (hgfin.image ψ)).trans (Set.ncard_image_le hgfin)

private noncomputable def wiringOfHom {V W : Type*} {Γ : SimpleGraph V} {Y : SimpleGraph W}
    (φ : Γ →g Y) : SimpleGraph.Wiring Γ Y where
  vertexMap := φ
  edgeWalk e := SimpleGraph.Walk.cons (φ.map_rel (SimpleGraph.edgeFst_adj_edgeSnd Γ e)) .nil

private lemma wiringOfHom_isCoarse_one {V W : Type*} {Γ : SimpleGraph V} {Y : SimpleGraph W}
    {φ : Γ →g Y} (hφ : Function.Injective φ) : (wiringOfHom φ).IsCoarse 1 := by
  rw [SimpleGraph.Wiring.isCoarse_iff]
  refine ⟨fun _ ↦ Set.encard_le_one_iff.mpr fun _ _ ha hb ↦ hφ (ha.trans hb.symm), fun _ ↦ ?_⟩
  refine Set.encard_le_one_iff.mpr fun e₁ e₂ h₁ h₂ ↦ Subtype.ext ?_
  simp only [Set.mem_ofPred_eq, wiringOfHom, Walk.edges_cons, Walk.edges_nil,
    List.mem_singleton] at h₁ h₂
  have hmap : e₁.1.map φ = e₂.1.map φ := by
    rw [← SimpleGraph.mk_edgeFst_edgeSnd Γ e₁, ← SimpleGraph.mk_edgeFst_edgeSnd Γ e₂]
    exact h₁.symm.trans h₂
  exact (Sym2.map.injective hφ) hmap

private lemma wiringOfHom_volume_le {V W : Type*} [Finite V] {Γ : SimpleGraph V} {Y : SimpleGraph W}
    (φ : Γ →g Y) : (wiringOfHom φ).volume ≤ Nat.card V := by
  have hsub : (wiringOfHom φ).imageVerts ⊆ Set.range φ := by
    intro w hw
    rcases SimpleGraph.Wiring.mem_imageVerts_iff.mp hw with ⟨v, rfl⟩ | ⟨e, he⟩
    · exact ⟨v, rfl⟩
    · simp only [wiringOfHom, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨SimpleGraph.edgeFst Γ e, rfl⟩
      · exact ⟨SimpleGraph.edgeSnd Γ e, rfl⟩
  rw [SimpleGraph.Wiring.volume_def]
  calc (wiringOfHom φ).imageVerts.ncard
      ≤ (Set.range φ).ncard := Set.ncard_le_ncard hsub (Set.finite_range φ)
    _ = (φ '' (Set.univ : Set V)).ncard := by simp
    _ ≤ (Set.univ : Set V).ncard := Set.ncard_image_le Set.finite_univ
    _ = Nat.card V := Set.ncard_univ V

private def graphYHom (f : ℕ+ → ℕ) (m : ℕ+) : graphYn f m →g graphY f where
  toFun v := ⟨m, v⟩
  map_rel' {u v} h := by
    rw [graphY_def]
    exact (sigmaGraph_adj (graphYn f) u v).mpr h

private lemma graphYHom_injective (f : ℕ+ → ℕ) (m : ℕ+) :
    Function.Injective (graphYHom f m) := by
  intro a b h
  cases h
  rfl

private def sliceSubgraph (f : ℕ+ → ℕ) (H : (graphX f).Subgraph) (m : ℕ+) :
    (graphXn f m).Subgraph where
  verts := {v : VertX f m | (⟨m, v⟩ : Σ k : ℕ+, VertX f k) ∈ H.verts}
  Adj u v := H.Adj ⟨m, u⟩ ⟨m, v⟩
  adj_sub {u v} h := by
    have hadj : (graphX f).Adj ⟨m, u⟩ ⟨m, v⟩ := H.adj_sub h
    rw [graphX_def] at hadj
    exact (sigmaGraph_adj (graphXn f) u v).mp hadj
  edge_vert h := H.edge_vert h
  symm := ⟨fun _ _ h ↦ H.adj_symm h⟩

private noncomputable def activeFinset (f : ℕ+ → ℕ) (H : (graphX f).Subgraph)
    (hfin : H.verts.Finite) : Finset ℕ+ :=
  hfin.toFinset.image Sigma.fst

private lemma mem_activeFinset_of_mem_slice {f : ℕ+ → ℕ} {H : (graphX f).Subgraph}
    (hfin : H.verts.Finite) {m : ℕ+} {v : VertX f m} (hv : v ∈ (sliceSubgraph f H m).verts) :
    m ∈ activeFinset f H hfin :=
  Finset.mem_image.mpr ⟨⟨m, v⟩, hfin.mem_toFinset.mpr hv, rfl⟩

private lemma sum_ncard_sliceSubgraph_le (f : ℕ+ → ℕ) (H : (graphX f).Subgraph)
    (hfin : H.verts.Finite) (S : Finset ℕ+) :
    ∑ m ∈ S, (sliceSubgraph f H m).verts.ncard ≤ H.verts.ncard := by
  classical
  let T : ℕ+ → Finset (Σ k : ℕ+, VertX f k) := fun m ↦
    ((Set.toFinite (sliceSubgraph f H m).verts).toFinset).image (Sigma.mk m)
  have hT_card : ∀ m : ℕ+, (T m).card = (sliceSubgraph f H m).verts.ncard := fun m ↦ by
    have hinj : Function.Injective (Sigma.mk m : VertX f m → Σ k : ℕ+, VertX f k) := by
      intro a b h; cases h; rfl
    dsimp only [T]
    rw [Finset.card_image_of_injective _ hinj, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hT_disj : Set.PairwiseDisjoint (S : Set ℕ+) T := by
    intro m₁ _ m₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨v₂, _, h2⟩ := Finset.mem_image.mp hx₂
    exact hne (congrArg Sigma.fst h2).symm
  have hbi_sub : S.biUnion T ⊆ hfin.toFinset := by
    intro x hx
    obtain ⟨m, _, hxm⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hxm
    exact hfin.mem_toFinset.mpr ((Set.toFinite (sliceSubgraph f H m).verts).mem_toFinset.mp hv)
  calc ∑ m ∈ S, (sliceSubgraph f H m).verts.ncard
      = ∑ m ∈ S, (T m).card := Finset.sum_congr rfl fun m _ ↦ (hT_card m).symm
    _ = (S.biUnion T).card := (Finset.card_biUnion hT_disj).symm
    _ ≤ hfin.toFinset.card := Finset.card_le_card hbi_sub
    _ = H.verts.ncard := by rw [← Set.ncard_coe_finset, hfin.coe_toFinset]

private noncomputable def assembleEdgeWalk (f : ℕ+ → ℕ) (H : (graphX f).Subgraph)
    (g : ∀ m : ℕ+, SimpleGraph.Wiring (sliceSubgraph f H m).coe (graphYn f m))
    {a b : H.verts} (hab : H.coe.Adj a b) :
    (graphY f).Walk
      ⟨a.1.1, (g a.1.1).vertexMap ⟨a.1.2, a.2⟩⟩
      ⟨b.1.1, (g b.1.1).vertexMap ⟨b.1.2, b.2⟩⟩ := by
  rcases a with ⟨⟨m, va⟩, ha⟩
  rcases b with ⟨⟨m', vb⟩, hb⟩
  have hadjX : (graphX f).Adj ⟨m, va⟩ ⟨m', vb⟩ := H.adj_sub hab
  have hm : m = m' := by
    rw [graphX_def] at hadjX
    exact sigmaGraph_adj_fst_eq hadjX
  subst hm
  have hadjS : (sliceSubgraph f H m).coe.Adj ⟨va, ha⟩ ⟨vb, hb⟩ := hab
  exact (orientWalk (g m) hadjS).map (graphYHom f m)

private lemma mem_edges_assembleEdgeWalk {f : ℕ+ → ℕ} {H : (graphX f).Subgraph}
    {g : ∀ m : ℕ+, SimpleGraph.Wiring (sliceSubgraph f H m).coe (graphYn f m)}
    {a b : H.verts} (hab : H.coe.Adj a b) {e' : Sym2 (Σ k : ℕ+, VertY f k)}
    (he' : e' ∈ (assembleEdgeWalk f H g hab).edges) :
    ∃ (m : ℕ+) (ua ub : (sliceSubgraph f H m).verts)
      (hadj : (sliceSubgraph f H m).coe.Adj ua ub) (eY : Sym2 (VertY f m)),
      a.1 = ⟨m, ua.1⟩ ∧ b.1 = ⟨m, ub.1⟩ ∧
      eY ∈ ((g m).edgeWalk ⟨s(ua, ub), (sliceSubgraph f H m).coe.mem_edgeSet.mpr hadj⟩).edges ∧
      e' = eY.map (graphYHom f m) := by
  rcases a with ⟨⟨m, va⟩, ha⟩
  rcases b with ⟨⟨m', vb⟩, hb⟩
  have hadjX : (graphX f).Adj ⟨m, va⟩ ⟨m', vb⟩ := H.adj_sub hab
  have hm : m = m' := by
    rw [graphX_def] at hadjX
    exact sigmaGraph_adj_fst_eq hadjX
  subst hm
  have hadjS : (sliceSubgraph f H m).coe.Adj ⟨va, ha⟩ ⟨vb, hb⟩ := hab
  have he'' : e' ∈ ((orientWalk (g m) hadjS).map (graphYHom f m)).edges := he'
  rw [Walk.edges_map, List.mem_map] at he''
  obtain ⟨eY, heY, rfl⟩ := he''
  exact ⟨m, ⟨va, ha⟩, ⟨vb, hb⟩, hadjS, eY, rfl, rfl, mem_edges_orientWalk (g m) hadjS heY, rfl⟩

private lemma mem_support_assembleEdgeWalk {f : ℕ+ → ℕ} {H : (graphX f).Subgraph}
    {g : ∀ m : ℕ+, SimpleGraph.Wiring (sliceSubgraph f H m).coe (graphYn f m)}
    {a b : H.verts} (hab : H.coe.Adj a b) {w : Σ k : ℕ+, VertY f k}
    (hw : w ∈ (assembleEdgeWalk f H g hab).support) :
    ∃ (m : ℕ+) (ua ub : (sliceSubgraph f H m).verts)
      (hadj : (sliceSubgraph f H m).coe.Adj ua ub) (y : VertY f m),
      a.1 = ⟨m, ua.1⟩ ∧
      y ∈ ((g m).edgeWalk ⟨s(ua, ub), (sliceSubgraph f H m).coe.mem_edgeSet.mpr hadj⟩).support ∧
      w = ⟨m, y⟩ := by
  rcases a with ⟨⟨m, va⟩, ha⟩
  rcases b with ⟨⟨m', vb⟩, hb⟩
  have hadjX : (graphX f).Adj ⟨m, va⟩ ⟨m', vb⟩ := H.adj_sub hab
  have hm : m = m' := by
    rw [graphX_def] at hadjX
    exact sigmaGraph_adj_fst_eq hadjX
  subst hm
  have hadjS : (sliceSubgraph f H m).coe.Adj ⟨va, ha⟩ ⟨vb, hb⟩ := hab
  have hw' : w ∈ ((orientWalk (g m) hadjS).map (graphYHom f m)).support := hw
  rw [Walk.support_map, List.mem_map] at hw'
  obtain ⟨y, hy, rfl⟩ := hw'
  exact ⟨m, ⟨va, ha⟩, ⟨vb, hb⟩, hadjS, y, rfl, mem_support_orientWalk (g m) hadjS hy, rfl⟩

private noncomputable def assembleSigmaWiring (f : ℕ+ → ℕ) (H : (graphX f).Subgraph)
    (g : ∀ m : ℕ+, SimpleGraph.Wiring (sliceSubgraph f H m).coe (graphYn f m)) :
    SimpleGraph.Wiring H.coe (graphY f) where
  vertexMap x := ⟨x.1.1, (g x.1.1).vertexMap ⟨x.1.2, x.2⟩⟩
  edgeWalk e := assembleEdgeWalk f H g (SimpleGraph.edgeFst_adj_edgeSnd H.coe e)

private lemma assembleSigmaWiring_isCoarse {f : ℕ+ → ℕ} {H : (graphX f).Subgraph}
    {g : ∀ m : ℕ+, SimpleGraph.Wiring (sliceSubgraph f H m).coe (graphYn f m)}
    {k : ℕ} (hg : ∀ m : ℕ+, (g m).IsCoarse k) :
    (assembleSigmaWiring f H g).IsCoarse k := by
  rw [SimpleGraph.Wiring.isCoarse_iff]
  refine ⟨fun ⟨m, y⟩ ↦ ?_, fun e' ↦ ?_⟩
  · let inclV : (sliceSubgraph f H m).verts → H.verts := fun v ↦ ⟨⟨m, v.1⟩, v.2⟩
    have hinjV : Function.Injective inclV := by
      rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ h
      have hv : (⟨m, v₁⟩ : Σ n : ℕ+, VertX f n) = ⟨m, v₂⟩ := congrArg Subtype.val h
      cases hv
      rfl
    have hsub : (assembleSigmaWiring f H g).vertexMap ⁻¹' {⟨m, y⟩} ⊆
        inclV '' ((g m).vertexMap ⁻¹' {y}) := by
      rintro ⟨⟨mx, vx⟩, hx⟩ hmem
      have hmx : mx = m := congrArg Sigma.fst hmem
      subst hmx
      have hy : (g mx).vertexMap ⟨vx, hx⟩ = y := by
        simpa [assembleSigmaWiring] using hmem
      exact ⟨⟨vx, hx⟩, hy, rfl⟩
    have hgm := (SimpleGraph.Wiring.isCoarse_iff k (g m)).mp (hg m)
    calc ((assembleSigmaWiring f H g).vertexMap ⁻¹' {⟨m, y⟩}).encard
        ≤ (inclV '' ((g m).vertexMap ⁻¹' {y})).encard := Set.encard_le_encard hsub
      _ = ((g m).vertexMap ⁻¹' {y}).encard := hinjV.encard_image _
      _ ≤ k := hgm.1 y
  · induction e' using Sym2.ind with
    | _ p q =>
      rcases p with ⟨mp, yp⟩
      rcases q with ⟨mq, yq⟩
      by_cases hm : mp = mq
      · subst hm
        let inclV : (sliceSubgraph f H mp).verts → H.verts := fun v ↦ ⟨⟨mp, v.1⟩, v.2⟩
        have hinjV : Function.Injective inclV := by
          rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ h
          have hv : (⟨mp, v₁⟩ : Σ n : ℕ+, VertX f n) = ⟨mp, v₂⟩ := congrArg Subtype.val h
          cases hv
          rfl
        let inclE : (sliceSubgraph f H mp).coe.edgeSet → H.coe.edgeSet := fun e ↦
          ⟨e.1.map inclV, by
            rcases e with ⟨e₁, he₁⟩
            induction e₁ using Sym2.ind with
            | _ u v => exact he₁⟩
        have hinjE : Function.Injective inclE := by
          intro e₁ e₂ heq
          apply Subtype.ext
          exact (Sym2.map.injective hinjV) (congrArg Subtype.val heq)
        have hsub : {e : H.coe.edgeSet |
              s((⟨mp, yp⟩ : Σ n : ℕ+, VertY f n), ⟨mp, yq⟩) ∈
                ((assembleSigmaWiring f H g).edgeWalk e).edges} ⊆
            inclE '' {e_m : (sliceSubgraph f H mp).coe.edgeSet |
              s(yp, yq) ∈ ((g mp).edgeWalk e_m).edges} := by
          intro e he
          obtain ⟨m, ua, ub, hadjS, eY, ha_eq, hb_eq, heY_mem, heq⟩ :=
            mem_edges_assembleEdgeWalk (SimpleGraph.edgeFst_adj_edgeSnd H.coe e) he
          have hm_eq : m = mp := by
            induction eY using Sym2.ind with
            | _ z₁ z₂ =>
              have hsym : s((⟨m, z₁⟩ : Σ n : ℕ+, VertY f n), ⟨m, z₂⟩) =
                  s(⟨mp, yp⟩, ⟨mp, yq⟩) := heq.symm
              rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact congrArg Sigma.fst h1
              · exact congrArg Sigma.fst h1
          subst hm_eq
          have heY_eq : eY = s(yp, yq) :=
            (Sym2.map.injective (graphYHom_injective f m)) heq.symm
          have ha_sub : SimpleGraph.edgeFst H.coe e = ⟨⟨m, ua.1⟩, ua.2⟩ := Subtype.ext ha_eq
          have hb_sub : SimpleGraph.edgeSnd H.coe e = ⟨⟨m, ub.1⟩, ub.2⟩ := Subtype.ext hb_eq
          refine ⟨⟨s(ua, ub), (sliceSubgraph f H m).coe.mem_edgeSet.mpr hadjS⟩,
            heY_eq ▸ heY_mem, Subtype.ext ?_⟩
          rw [← SimpleGraph.mk_edgeFst_edgeSnd H.coe e, ha_sub, hb_sub]
          rfl
        have hgm := (SimpleGraph.Wiring.isCoarse_iff k (g mp)).mp (hg mp)
        calc ({e : H.coe.edgeSet |
                s((⟨mp, yp⟩ : Σ n : ℕ+, VertY f n), ⟨mp, yq⟩) ∈
                  ((assembleSigmaWiring f H g).edgeWalk e).edges}).encard
            ≤ (inclE '' {e_m : (sliceSubgraph f H mp).coe.edgeSet |
                s(yp, yq) ∈ ((g mp).edgeWalk e_m).edges}).encard := Set.encard_le_encard hsub
          _ = ({e_m : (sliceSubgraph f H mp).coe.edgeSet |
                s(yp, yq) ∈ ((g mp).edgeWalk e_m).edges}).encard := hinjE.encard_image _
          _ ≤ k := hgm.2 s(yp, yq)
      · have hemp : {e : H.coe.edgeSet |
              s((⟨mp, yp⟩ : Σ n : ℕ+, VertY f n), ⟨mq, yq⟩) ∈
                ((assembleSigmaWiring f H g).edgeWalk e).edges} = ∅ := by
          ext e
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro he
          obtain ⟨m, _, _, _, eY, _, _, _, heq⟩ :=
            mem_edges_assembleEdgeWalk (SimpleGraph.edgeFst_adj_edgeSnd H.coe e) he
          induction eY using Sym2.ind with
          | _ z₁ z₂ =>
            have hsym : s((⟨m, z₁⟩ : Σ n : ℕ+, VertY f n), ⟨m, z₂⟩) =
                s(⟨mp, yp⟩, ⟨mq, yq⟩) := heq.symm
            rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hm ((congrArg Sigma.fst h1).symm.trans (congrArg Sigma.fst h2))
            · exact hm ((congrArg Sigma.fst h2).symm.trans (congrArg Sigma.fst h1))
        rw [hemp, Set.encard_empty]
        exact bot_le

private lemma assembleSigmaWiring_volume_le (f : ℕ+ → ℕ) (H : (graphX f).Subgraph)
    (hfin : H.verts.Finite)
    (g : ∀ m : ℕ+, SimpleGraph.Wiring (sliceSubgraph f H m).coe (graphYn f m)) :
    (assembleSigmaWiring f H g).volume ≤ ∑ m ∈ activeFinset f H hfin, (g m).volume := by
  classical
  have hsub : (assembleSigmaWiring f H g).imageVerts ⊆
      ⋃ m ∈ (activeFinset f H hfin : Set ℕ+), (Sigma.mk m) '' (g m).imageVerts := by
    intro w hw
    rcases SimpleGraph.Wiring.mem_imageVerts_iff.mp hw with ⟨⟨⟨m, v⟩, hv⟩, rfl⟩ | ⟨e, he⟩
    · refine Set.mem_biUnion (mem_activeFinset_of_mem_slice hfin hv) ?_
      exact ⟨(g m).vertexMap ⟨v, hv⟩, (g m).vertexMap_mem_imageVerts _, rfl⟩
    · obtain ⟨m, ua, _, _, y, _, hy, rfl⟩ :=
        mem_support_assembleEdgeWalk (SimpleGraph.edgeFst_adj_edgeSnd H.coe e) he
      refine Set.mem_biUnion (mem_activeFinset_of_mem_slice hfin ua.2) ?_
      exact ⟨y, SimpleGraph.Wiring.mem_imageVerts_iff.mpr (Or.inr ⟨_, hy⟩), rfl⟩
  have hbi_enc : ∀ (S : Finset ℕ+) (F : ℕ+ → Set (Σ m : ℕ+, VertY f m)),
      (⋃ m ∈ (S : Set ℕ+), F m).encard ≤ ∑ m ∈ S, (F m).encard := by
    intro S F
    induction S using Finset.induction with
    | empty => simp
    | insert a s has ih =>
      rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert has]
      exact (Set.encard_union_le _ _).trans (add_le_add_right ih _)
  have henc : ((assembleSigmaWiring f H g).volume : ℕ∞) ≤
      ((∑ m ∈ activeFinset f H hfin, (g m).volume : ℕ) : ℕ∞) := by
    have : Finite H.verts := hfin.to_subtype
    rw [← (assembleSigmaWiring f H g).evolume_eq_volume]
    calc (assembleSigmaWiring f H g).evolume
        ≤ (⋃ m ∈ (activeFinset f H hfin : Set ℕ+), (Sigma.mk m) '' (g m).imageVerts).encard :=
          Set.encard_le_encard hsub
      _ ≤ ∑ m ∈ activeFinset f H hfin, ((Sigma.mk m) '' (g m).imageVerts).encard :=
          hbi_enc (activeFinset f H hfin) _
      _ = ∑ m ∈ activeFinset f H hfin, (g m).imageVerts.encard :=
          Finset.sum_congr rfl fun m _ ↦ (graphYHom_injective f m).encard_image _
      _ = ∑ m ∈ activeFinset f H hfin, ((g m).volume : ℕ∞) :=
          Finset.sum_congr rfl fun m _ ↦ (g m).evolume_eq_volume
      _ = ((∑ m ∈ activeFinset f H hfin, (g m).volume : ℕ) : ℕ∞) := by push_cast; rfl
  exact Nat.cast_le.mp henc

end Assembly

/-! ### 2. Subdivision `1`-Wiring of $X_n$ into $Y_n$ -/

section Subdivision

/-- Vertex embedding of $X_n$ into $Y_n$ scaling the vertical coordinate by
`twoExpTower (2 * n)`. -/
@[reducible] def subdivVertex (f : ℕ+ → ℕ) (n : ℕ+) (v : VertX f n) : VertY f n :=
  (v.1, ⟨twoExpTower (2 * (n : ℕ)) * (v.2 : ℕ), by
    have hmul : twoExpTower (2 * (n : ℕ)) * (v.2 : ℕ) ≤
        twoExpTower (2 * (n : ℕ)) * (twoExpTower (2 * (n : ℕ)) * f n) :=
      Nat.mul_le_mul_left _ (Nat.lt_succ_iff.mp v.2.isLt)
    rw [← mul_assoc, ← twoExpTower_succ] at hmul
    omega⟩)

private lemma subdivVertex_injective (f : ℕ+ → ℕ) (n : ℕ+) :
    Function.Injective (subdivVertex f n) := by
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  have hi : i₁ = i₂ := congrArg Prod.fst h
  have hj_mul : twoExpTower (2 * (n : ℕ)) * (j₁ : ℕ) = twoExpTower (2 * (n : ℕ)) * (j₂ : ℕ) :=
    congrArg (fun p : VertY f n ↦ (p.2 : ℕ)) h
  have hj : (j₁ : ℕ) = (j₂ : ℕ) := Nat.eq_of_mul_eq_mul_left (twoExpTower_pos _) hj_mul
  exact Prod.ext hi (Fin.ext hj)

/-- Vertical path of length `d` along column `i` from height `a` to `a + d` in
`subdividedGridGraph w L`. -/
def vertWalkStep (w L : ℕ) (i : Fin w) :
    ∀ (a d : ℕ) (h : a + d < L * w + 1),
      (subdividedGridGraph w L).Walk (i, ⟨a, by omega⟩) (i, ⟨a + d, h⟩)
  | _, 0, _ => .nil
  | a, d + 1, h =>
    have hadj : (subdividedGridGraph w L).Adj
        (i, ⟨a, by omega⟩) (i, ⟨a + 1, by omega⟩) :=
      adj_vert_succ i (by omega)
    have hrest := vertWalkStep w L i (a + 1) d (by rw [add_right_comm]; exact h)
    (SimpleGraph.Walk.cons hadj hrest).copy rfl (by congr 1; ext; dsimp; omega)

private lemma mem_edges_vertWalkStep_iff {w L : ℕ} (i : Fin w) :
    ∀ (a d : ℕ) (h : a + d < L * w + 1) (e' : Sym2 (Fin w × Fin (L * w + 1))),
      e' ∈ (vertWalkStep w L i a d h).edges ↔
        ∃ k : ℕ, ∃ hk : k < d,
          e' = s((i, ⟨a + k, by omega⟩), (i, ⟨a + k + 1, by omega⟩)) := by
  intro a d
  induction d generalizing a with
  | zero =>
    intro h e'
    simp [vertWalkStep]
  | succ d ih =>
    intro h e'
    dsimp only [vertWalkStep]
    rw [SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_cons, List.mem_cons]
    rw [ih (a + 1) (by rw [add_right_comm]; exact h) e']
    constructor
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact ⟨0, Nat.succ_pos d, rfl⟩
      · refine ⟨k + 1, Nat.succ_lt_succ hk, ?_⟩
        have hp1 : (i, (⟨a + 1 + k, by omega⟩ : Fin (L * w + 1))) =
            (i, (⟨a + (k + 1), by omega⟩ : Fin (L * w + 1))) :=
          Prod.ext rfl (Fin.ext (by dsimp; omega))
        have hp2 : (i, (⟨a + 1 + k + 1, by omega⟩ : Fin (L * w + 1))) =
            (i, (⟨a + (k + 1) + 1, by omega⟩ : Fin (L * w + 1))) :=
          Prod.ext rfl (Fin.ext (by dsimp; omega))
        rw [hp1, hp2]
    · rintro ⟨k, hk, rfl⟩
      cases k with
      | zero => exact Or.inl rfl
      | succ k =>
        refine Or.inr ⟨k, Nat.lt_of_succ_lt_succ hk, ?_⟩
        have hp1 : (i, (⟨a + (k + 1), by omega⟩ : Fin (L * w + 1))) =
            (i, (⟨a + 1 + k, by omega⟩ : Fin (L * w + 1))) :=
          Prod.ext rfl (Fin.ext (by dsimp; omega))
        have hp2 : (i, (⟨a + (k + 1) + 1, by omega⟩ : Fin (L * w + 1))) =
            (i, (⟨a + 1 + k + 1, by omega⟩ : Fin (L * w + 1))) :=
          Prod.ext rfl (Fin.ext (by dsimp; omega))
        rw [hp1, hp2]

/-- Edge-walk assignment for `subdivisionWiring`. -/
noncomputable def subdivEdgeWalk (f : ℕ+ → ℕ) (n : ℕ+)
    (e : (graphXn f n).edgeSet) :
    (subdividedGridGraph (f n) (twoExpTower (2 * (n : ℕ) + 1))).Walk
      (subdivVertex f n (SimpleGraph.edgeFst (graphXn f n) e))
      (subdivVertex f n (SimpleGraph.edgeSnd (graphXn f n) e)) := by
  classical
  let u := SimpleGraph.edgeFst (graphXn f n) e
  let v := SimpleGraph.edgeSnd (graphXn f n) e
  have hadj : (graphXn f n).Adj u v := SimpleGraph.edgeFst_adj_edgeSnd (graphXn f n) e
  rw [graphXn_def, subdividedGridGraph_adj] at hadj
  exact if h2 : u.2 = v.2 then
    have hhoriz : twoExpTower (2 * (n : ℕ)) ∣ (u.2 : ℕ) ∧
        ((u.1 : ℕ) + 1 = (v.1 : ℕ) ∨ (v.1 : ℕ) + 1 = (u.1 : ℕ)) := by
      rcases hadj with ⟨_, hj⟩ | ⟨_, hdvd, hi⟩
      · exfalso; rcases hj with h | h <;> omega
      · exact ⟨hdvd, hi⟩
    have hdvdY : twoExpTower (2 * (n : ℕ) + 1) ∣ ((subdivVertex f n u).2 : ℕ) := by
      have hval : ((subdivVertex f n u).2 : ℕ) = twoExpTower (2 * (n : ℕ)) * (u.2 : ℕ) := rfl
      rw [hval, twoExpTower_succ]
      exact Nat.mul_dvd_mul_left _ hhoriz.1
    have hadjY : (subdividedGridGraph (f n) (twoExpTower (2 * (n : ℕ) + 1))).Adj
        (subdivVertex f n u) (subdivVertex f n v) := by
      rw [subdividedGridGraph_adj]
      exact Or.inr ⟨Fin.ext (by simp [h2]), hdvdY, hhoriz.2⟩
    SimpleGraph.Walk.cons hadjY .nil
  else
    have hvert : u.1 = v.1 ∧ ((u.2 : ℕ) + 1 = (v.2 : ℕ) ∨ (v.2 : ℕ) + 1 = (u.2 : ℕ)) := by
      rcases hadj with h | ⟨hj, _⟩
      · exact h
      · exact absurd hj h2
    if hinc : (u.2 : ℕ) + 1 = (v.2 : ℕ) then
      let p := vertWalkStep (f n) (twoExpTower (2 * (n : ℕ) + 1)) u.1
        (twoExpTower (2 * (n : ℕ)) * (u.2 : ℕ)) (twoExpTower (2 * (n : ℕ)))
        (by
          have hmul : twoExpTower (2 * (n : ℕ)) * (v.2 : ℕ) ≤
              twoExpTower (2 * (n : ℕ)) * (twoExpTower (2 * (n : ℕ)) * f n) :=
            Nat.mul_le_mul_left _ (Nat.lt_succ_iff.mp v.2.isLt)
          rw [← mul_assoc, ← twoExpTower_succ] at hmul
          rw [← hinc, mul_add, mul_one] at hmul
          omega)
      p.copy rfl (Prod.ext (by dsimp [subdivVertex]; exact hvert.1)
        (Fin.ext (by dsimp [subdivVertex]; rw [← hinc, mul_add, mul_one])))
    else
      have hdec : (v.2 : ℕ) + 1 = (u.2 : ℕ) := hvert.2.resolve_left hinc
      let p := vertWalkStep (f n) (twoExpTower (2 * (n : ℕ) + 1)) v.1
        (twoExpTower (2 * (n : ℕ)) * (v.2 : ℕ)) (twoExpTower (2 * (n : ℕ)))
        (by
          have hmul : twoExpTower (2 * (n : ℕ)) * (u.2 : ℕ) ≤
              twoExpTower (2 * (n : ℕ)) * (twoExpTower (2 * (n : ℕ)) * f n) :=
            Nat.mul_le_mul_left _ (Nat.lt_succ_iff.mp u.2.isLt)
          rw [← mul_assoc, ← twoExpTower_succ] at hmul
          rw [← hdec, mul_add, mul_one] at hmul
          omega)
      p.reverse.copy (Prod.ext (by dsimp [subdivVertex]; exact hvert.1.symm)
        (Fin.ext (by dsimp [subdivVertex]; rw [← hdec, mul_add, mul_one]))) rfl

/-- Explicit coarse $1$-wiring from $X_n$ into $Y_n$ realizing $Y_n$ as a subdivision of $X_n$. -/
noncomputable def subdivisionWiring (f : ℕ+ → ℕ) (n : ℕ+) :
    SimpleGraph.Wiring (graphXn f n) (graphYn f n) where
  vertexMap := subdivVertex f n
  edgeWalk := subdivEdgeWalk f n

/-- First coordinate of `(subdivisionWiring f n).vertexMap v` equals `v.1`. -/
@[simp]
theorem subdivisionWiring_vertexMap_fst (f : ℕ+ → ℕ) (n : ℕ+) (v : VertX f n) :
    ((subdivisionWiring f n).vertexMap v).1 = v.1 := rfl

/-- Second coordinate value of `(subdivisionWiring f n).vertexMap v` equals
`twoExpTower (2 * n) * v.2`. -/
@[simp]
theorem subdivisionWiring_vertexMap_snd_val (f : ℕ+ → ℕ) (n : ℕ+) (v : VertX f n) :
    (((subdivisionWiring f n).vertexMap v).2 : ℕ) = twoExpTower (2 * (n : ℕ)) * (v.2 : ℕ) := rfl

private lemma mem_edges_subdivEdgeWalk_cases {f : ℕ+ → ℕ} {n : ℕ+}
    {e : (graphXn f n).edgeSet} {e' : Sym2 (VertY f n)}
    (he' : e' ∈ ((subdivisionWiring f n).edgeWalk e).edges) :
    ((SimpleGraph.edgeFst (graphXn f n) e).2 = (SimpleGraph.edgeSnd (graphXn f n) e).2 ∧
      e' = s(subdivVertex f n (SimpleGraph.edgeFst (graphXn f n) e),
             subdivVertex f n (SimpleGraph.edgeSnd (graphXn f n) e))) ∨
    (∃ (i : Fin (f n)) (j k : ℕ),
      k < twoExpTower (2 * (n : ℕ)) ∧
      (SimpleGraph.edgeFst (graphXn f n) e).1 = i ∧
      (SimpleGraph.edgeSnd (graphXn f n) e).1 = i ∧
      ((((SimpleGraph.edgeFst (graphXn f n) e).2 : ℕ) = j ∧
        ((SimpleGraph.edgeSnd (graphXn f n) e).2 : ℕ) = j + 1) ∨
       (((SimpleGraph.edgeFst (graphXn f n) e).2 : ℕ) = j + 1 ∧
        ((SimpleGraph.edgeSnd (graphXn f n) e).2 : ℕ) = j)) ∧
      ∃ (hy₁ : twoExpTower (2 * (n : ℕ)) * j + k < twoExpTower (2 * (n : ℕ) + 1) * f n + 1)
        (hy₂ : twoExpTower (2 * (n : ℕ)) * j + k + 1 < twoExpTower (2 * (n : ℕ) + 1) * f n + 1),
        e' = s((i, ⟨twoExpTower (2 * (n : ℕ)) * j + k, hy₁⟩),
               (i, ⟨twoExpTower (2 * (n : ℕ)) * j + k + 1, hy₂⟩))) := by
  classical
  change e' ∈ (subdivEdgeWalk f n e).edges at he'
  dsimp only [subdivEdgeWalk] at he'
  let u := SimpleGraph.edgeFst (graphXn f n) e
  let v := SimpleGraph.edgeSnd (graphXn f n) e
  have hadj : (graphXn f n).Adj u v := SimpleGraph.edgeFst_adj_edgeSnd (graphXn f n) e
  rw [graphXn_def, subdividedGridGraph_adj] at hadj
  split_ifs at he' with h2 hinc
  · simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
      List.mem_singleton] at he'
    exact Or.inl ⟨h2, he'⟩
  · have hvert : u.1 = v.1 ∧ ((u.2 : ℕ) + 1 = (v.2 : ℕ) ∨ (v.2 : ℕ) + 1 = (u.2 : ℕ)) := by
      rcases hadj with h | ⟨hj, _⟩
      · exact h
      · exact absurd hj h2
    rw [SimpleGraph.Walk.edges_copy,
      mem_edges_vertWalkStep_iff (L := twoExpTower (2 * (n : ℕ) + 1)) u.1] at he'
    obtain ⟨k, hk, rfl⟩ := he'
    exact Or.inr ⟨u.1, (u.2 : ℕ), k, hk, rfl, hvert.1.symm, Or.inl ⟨rfl, hinc.symm⟩, _, _, rfl⟩
  · have hvert : u.1 = v.1 ∧ ((u.2 : ℕ) + 1 = (v.2 : ℕ) ∨ (v.2 : ℕ) + 1 = (u.2 : ℕ)) := by
      rcases hadj with h | ⟨hj, _⟩
      · exact h
      · exact absurd hj h2
    have hdec : (v.2 : ℕ) + 1 = (u.2 : ℕ) := hvert.2.resolve_left hinc
    rw [SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_reverse, List.mem_reverse,
      mem_edges_vertWalkStep_iff (L := twoExpTower (2 * (n : ℕ) + 1)) v.1] at he'
    obtain ⟨k, hk, rfl⟩ := he'
    exact Or.inr ⟨v.1, (v.2 : ℕ), k, hk, hvert.1, rfl, Or.inr ⟨hdec.symm, rfl⟩, _, _, rfl⟩

private lemma horiz_ne_vert_subdiv {f : ℕ+ → ℕ} {n : ℕ+} {e₁ : (graphXn f n).edgeSet}
    {i : Fin (f n)} {y₁ : ℕ}
    {hy₁ : y₁ < twoExpTower (2 * (n : ℕ) + 1) * f n + 1}
    {hy₂ : y₁ + 1 < twoExpTower (2 * (n : ℕ) + 1) * f n + 1}
    (h2 : (SimpleGraph.edgeFst (graphXn f n) e₁).2 = (SimpleGraph.edgeSnd (graphXn f n) e₁).2)
    (heq : s(subdivVertex f n (SimpleGraph.edgeFst (graphXn f n) e₁),
             subdivVertex f n (SimpleGraph.edgeSnd (graphXn f n) e₁)) =
           s((i, ⟨y₁, hy₁⟩), (i, ⟨y₁ + 1, hy₂⟩))) : False := by
  have heq_snd : ((subdivVertex f n (SimpleGraph.edgeFst (graphXn f n) e₁)).2 : ℕ) =
      ((subdivVertex f n (SimpleGraph.edgeSnd (graphXn f n) e₁)).2 : ℕ) := by
    simp [h2]
  rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
  · have h1 := congrArg (fun p : VertY f n ↦ (p.2 : ℕ)) ha
    have h2' := congrArg (fun p : VertY f n ↦ (p.2 : ℕ)) hb
    dsimp [subdivVertex] at heq_snd h1 h2'
    omega

/-- `subdivisionWiring f n` is a coarse $1$-wiring. -/
theorem subdivisionWiring_isCoarse_one (f : ℕ+ → ℕ) (n : ℕ+) :
    (subdivisionWiring f n).IsCoarse 1 := by
  rw [SimpleGraph.Wiring.isCoarse_iff]
  refine ⟨fun w ↦ Set.encard_le_one_iff.mpr fun a b ha hb ↦
    subdivVertex_injective f n (ha.trans hb.symm), fun e' ↦ ?_⟩
  refine Set.encard_le_one_iff.mpr fun e₁ e₂ h₁ h₂ ↦ Subtype.ext ?_
  have hc₁ := mem_edges_subdivEdgeWalk_cases h₁
  have hc₂ := mem_edges_subdivEdgeWalk_cases h₂
  rcases hc₁ with ⟨h2₁, heq₁⟩ | ⟨i₁, j₁, k₁, hk₁, hf₁, hs₁, huv₁, hy₁₁, hy₁₂, heq₁⟩
  · rcases hc₂ with ⟨_, heq₂⟩ | ⟨i₂, j₂, k₂, _, _, _, _, hy₂₁, hy₂₂, heq₂⟩
    · have hmap : e₁.1.map (subdivVertex f n) = e₂.1.map (subdivVertex f n) := by
        rw [← SimpleGraph.mk_edgeFst_edgeSnd (graphXn f n) e₁,
          ← SimpleGraph.mk_edgeFst_edgeSnd (graphXn f n) e₂]
        exact heq₁.symm.trans heq₂
      exact congrArg Subtype.val
        (Subtype.ext ((Sym2.map.injective (subdivVertex_injective f n)) hmap))
    · exact absurd (heq₁.symm.trans heq₂) (horiz_ne_vert_subdiv h2₁)
  · rcases hc₂ with ⟨h2₂, heq₂⟩ | ⟨i₂, j₂, k₂, hk₂, hf₂, hs₂, huv₂, hy₂₁, hy₂₂, heq₂⟩
    · exact absurd (heq₂.symm.trans heq₁) (horiz_ne_vert_subdiv h2₂)
    · have hsym := heq₁.symm.trans heq₂
      have hi_eq : i₁ = i₂ := by
        rcases Sym2.eq_iff.mp hsym with ⟨ha, _⟩ | ⟨ha, _⟩ <;> exact congrArg Prod.fst ha
      have hy_eq : twoExpTower (2 * (n : ℕ)) * j₁ + k₁ =
          twoExpTower (2 * (n : ℕ)) * j₂ + k₂ := by
        rcases Sym2.eq_iff.mp hsym with ⟨ha, _⟩ | ⟨ha, hb⟩
        · exact congrArg (fun p : VertY f n ↦ (p.2 : ℕ)) ha
        · have h1' := congrArg (fun p : VertY f n ↦ (p.2 : ℕ)) ha
          have h2' := congrArg (fun p : VertY f n ↦ (p.2 : ℕ)) hb
          dsimp at h1' h2'
          omega
      have hj_eq : j₁ = j₂ := by
        rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
        · have hstep : twoExpTower (2 * (n : ℕ)) * (j₁ + 1) ≤ twoExpTower (2 * (n : ℕ)) * j₂ :=
            Nat.mul_le_mul_left _ hlt
          rw [mul_add, mul_one] at hstep
          omega
        · rfl
        · have hstep : twoExpTower (2 * (n : ℕ)) * (j₂ + 1) ≤ twoExpTower (2 * (n : ℕ)) * j₁ :=
            Nat.mul_le_mul_left _ hgt
          rw [mul_add, mul_one] at hstep
          omega
      subst hi_eq hj_eq
      have hpair : ∀ (e : (graphXn f n).edgeSet)
          (hf : (SimpleGraph.edgeFst (graphXn f n) e).1 = i₁)
          (hs : (SimpleGraph.edgeSnd (graphXn f n) e).1 = i₁)
          (huv : (((SimpleGraph.edgeFst (graphXn f n) e).2 : ℕ) = j₁ ∧
              ((SimpleGraph.edgeSnd (graphXn f n) e).2 : ℕ) = j₁ + 1) ∨
            (((SimpleGraph.edgeFst (graphXn f n) e).2 : ℕ) = j₁ + 1 ∧
              ((SimpleGraph.edgeSnd (graphXn f n) e).2 : ℕ) = j₁))
          (h₀ : j₁ < twoExpTower (2 * (n : ℕ)) * f n + 1)
          (h₁' : j₁ + 1 < twoExpTower (2 * (n : ℕ)) * f n + 1),
          e.1 = s((i₁, ⟨j₁, h₀⟩), (i₁, ⟨j₁ + 1, h₁'⟩)) := by
        intro e hf hs huv h₀ h₁'
        rw [← SimpleGraph.mk_edgeFst_edgeSnd (graphXn f n) e]
        rcases huv with ⟨hfa, hsa⟩ | ⟨hfa, hsa⟩
        · have hfeq : SimpleGraph.edgeFst (graphXn f n) e = (i₁, ⟨j₁, h₀⟩) :=
            Prod.ext hf (Fin.ext hfa)
          have hseq : SimpleGraph.edgeSnd (graphXn f n) e = (i₁, ⟨j₁ + 1, h₁'⟩) :=
            Prod.ext hs (Fin.ext hsa)
          rw [hfeq, hseq]
        · have hfeq : SimpleGraph.edgeFst (graphXn f n) e = (i₁, ⟨j₁ + 1, h₁'⟩) :=
            Prod.ext hf (Fin.ext hfa)
          have hseq : SimpleGraph.edgeSnd (graphXn f n) e = (i₁, ⟨j₁, h₀⟩) :=
            Prod.ext hs (Fin.ext hsa)
          rw [hfeq, hseq, Sym2.eq_swap]
      have h₀ : j₁ < twoExpTower (2 * (n : ℕ)) * f n + 1 := by
        rcases huv₁ with ⟨hfa, _⟩ | ⟨_, hsa⟩
        · exact hfa ▸ (SimpleGraph.edgeFst (graphXn f n) e₁).2.isLt
        · exact hsa ▸ (SimpleGraph.edgeSnd (graphXn f n) e₁).2.isLt
      have h₁' : j₁ + 1 < twoExpTower (2 * (n : ℕ)) * f n + 1 := by
        rcases huv₁ with ⟨_, hsa⟩ | ⟨hfa, _⟩
        · exact hsa ▸ (SimpleGraph.edgeSnd (graphXn f n) e₁).2.isLt
        · exact hfa ▸ (SimpleGraph.edgeFst (graphXn f n) e₁).2.isLt
      exact (hpair e₁ hf₁ hs₁ huv₁ h₀ h₁').trans (hpair e₂ hf₂ hs₂ huv₂ h₀ h₁').symm

/-- The volume of `subdivisionWiring f n` is at most `volY f n`. -/
theorem subdivisionWiring_volume_le (f : ℕ+ → ℕ) (n : ℕ+) :
    (subdivisionWiring f n).volume ≤ volY f n := by
  rw [SimpleGraph.Wiring.volume_def, ← card_vertY f n, ← Nat.card_eq_fintype_card,
    ← Set.ncard_univ (VertY f n)]
  exact Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ

/-- Every subgraph of `graphXn f n` admits a coarse `1`-wiring into `graphY f` of volume at most
`volY f n`. -/
theorem exists_one_wiring_subgraph_graphXn (f : ℕ+ → ℕ) (n : ℕ+)
    (H : (graphXn f n).Subgraph) :
    ∃ g : SimpleGraph.Wiring H.coe (graphY f), g.IsCoarse 1 ∧ g.volume ≤ volY f n := by
  let g₁ := wiringPrecompHom H.hom (subdivisionWiring f n)
  let g := wiringPostcompHom (graphYHom f n) g₁
  have hg₁_c : g₁.IsCoarse 1 :=
    wiringPrecompHom_isCoarse SimpleGraph.Subgraph.hom_injective
      (subdivisionWiring_isCoarse_one f n)
  have hg_c : g.IsCoarse 1 := wiringPostcompHom_isCoarse (graphYHom_injective f n) hg₁_c
  have hg_vol : g.volume ≤ volY f n :=
    (wiringPostcompHom_volume_le (graphYHom f n) g₁ g₁.imageVerts_finite).trans
      ((wiringPrecompHom_volume_le H.hom (subdivisionWiring f n)
        (subdivisionWiring f n).imageVerts_finite).trans (subdivisionWiring_volume_le f n))
  exact ⟨g, hg_c, hg_vol⟩

end Subdivision

/-! ### 3. Horizontal Collapse on $X_n$ and Missing-Residue Embeddings on $X_m$ -/

section CollapseAndResidue

private lemma collapse_bound_lt {f : ℕ+ → ℕ} {n : ℕ+} {j : ℕ}
    (hj : j < twoExpTower (2 * (n : ℕ)) * f n + 1) :
    j < twoExpTower (2 * (n : ℕ) + 1) * f n + 1 := by
  have hle : twoExpTower (2 * (n : ℕ)) ≤ twoExpTower (2 * (n : ℕ) + 1) :=
    twoExpTower_mono (by omega)
  exact lt_of_lt_of_le hj (Nat.add_le_add_right (Nat.mul_le_mul_right _ hle) 1)

private def collapseVertex (f : ℕ+ → ℕ) (n : ℕ+) (hpos : 0 < f n) (v : VertX f n) :
    VertY f n :=
  (⟨0, hpos⟩, ⟨(v.2 : ℕ), collapse_bound_lt v.2.isLt⟩)

private noncomputable def collapseWiring (f : ℕ+ → ℕ) (n : ℕ+) (hpos : 0 < f n) :
    SimpleGraph.Wiring (graphXn f n) (graphYn f n) where
  vertexMap := collapseVertex f n hpos
  edgeWalk e := by
    classical
    let u := SimpleGraph.edgeFst (graphXn f n) e
    let v := SimpleGraph.edgeSnd (graphXn f n) e
    have hadj : (graphXn f n).Adj u v := SimpleGraph.edgeFst_adj_edgeSnd (graphXn f n) e
    rw [graphXn_def, subdividedGridGraph_adj] at hadj
    exact if h2 : u.2 = v.2 then
      SimpleGraph.Walk.nil.copy rfl
        (Prod.ext rfl (Fin.ext (by dsimp [collapseVertex]; exact congrArg Fin.val h2)))
    else
      have hvert : (u.2 : ℕ) + 1 = (v.2 : ℕ) ∨ (v.2 : ℕ) + 1 = (u.2 : ℕ) := by
        rcases hadj with ⟨_, hj⟩ | ⟨hj, _⟩
        · exact hj
        · exact absurd hj h2
      have hadjY : (graphYn f n).Adj (collapseVertex f n hpos u) (collapseVertex f n hpos v) := by
        rw [graphYn_def, subdividedGridGraph_adj]
        exact Or.inl ⟨rfl, hvert⟩
      SimpleGraph.Walk.cons hadjY .nil

private lemma collapseWiring_isCoarse (f : ℕ+ → ℕ) (n : ℕ+) (hpos : 0 < f n) :
    (collapseWiring f n hpos).IsCoarse (f n) := by
  classical
  rw [SimpleGraph.Wiring.isCoarse_iff]
  refine ⟨fun w ↦ ?_, fun e' ↦ ?_⟩
  · have hinj : Set.InjOn (Prod.fst : VertX f n → Fin (f n))
        ((collapseWiring f n hpos).vertexMap ⁻¹' {w}) := by
      intro a ha b hb hfst
      have h1 : (a.2 : ℕ) = (w.2 : ℕ) := congrArg (fun p : VertY f n ↦ (p.2 : ℕ)) ha
      have h2 : (b.2 : ℕ) = (w.2 : ℕ) := congrArg (fun p : VertY f n ↦ (p.2 : ℕ)) hb
      exact Prod.ext hfst (Fin.ext (h1.trans h2.symm))
    calc ((collapseWiring f n hpos).vertexMap ⁻¹' {w}).encard
        = (Prod.fst '' ((collapseWiring f n hpos).vertexMap ⁻¹' {w})).encard :=
          (hinj.encard_image).symm
      _ ≤ (Set.univ : Set (Fin (f n))).encard := Set.encard_le_encard (Set.subset_univ _)
      _ = (f n : ℕ∞) := by simp
  · have hinj : Set.InjOn (fun e : (graphXn f n).edgeSet ↦
          (SimpleGraph.edgeFst (graphXn f n) e).1)
        {e : (graphXn f n).edgeSet | e' ∈ ((collapseWiring f n hpos).edgeWalk e).edges} := by
      intro e₁ he₁ e₂ he₂ hfst
      have hEdge : ∀ (e : (graphXn f n).edgeSet),
          e' ∈ ((collapseWiring f n hpos).edgeWalk e).edges →
          (SimpleGraph.edgeFst (graphXn f n) e).1 = (SimpleGraph.edgeSnd (graphXn f n) e).1 ∧
          e' = s(collapseVertex f n hpos (SimpleGraph.edgeFst (graphXn f n) e),
                  collapseVertex f n hpos (SimpleGraph.edgeSnd (graphXn f n) e)) := by
        intro e he
        let u := SimpleGraph.edgeFst (graphXn f n) e
        let v := SimpleGraph.edgeSnd (graphXn f n) e
        have hadj : (graphXn f n).Adj u v := SimpleGraph.edgeFst_adj_edgeSnd (graphXn f n) e
        rw [graphXn_def, subdividedGridGraph_adj] at hadj
        dsimp only [collapseWiring] at he
        split_ifs at he with h2
        · simp at he
        · have huv1 : u.1 = v.1 := by
            rcases hadj with ⟨hi, _⟩ | ⟨hj, _⟩
            · exact hi
            · exact absurd hj h2
          simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
            List.mem_singleton] at he
          exact ⟨huv1, he⟩
      obtain ⟨huv₁, heq₁⟩ := hEdge e₁ he₁
      obtain ⟨huv₂, heq₂⟩ := hEdge e₂ he₂
      have hsym := heq₁.symm.trans heq₂
      apply Subtype.ext
      rw [← SimpleGraph.mk_edgeFst_edgeSnd (graphXn f n) e₁,
        ← SimpleGraph.mk_edgeFst_edgeSnd (graphXn f n) e₂]
      rcases Sym2.eq_iff.mp hsym with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hua : SimpleGraph.edgeFst (graphXn f n) e₁ = SimpleGraph.edgeFst (graphXn f n) e₂ :=
          Prod.ext hfst (Fin.ext (congrArg (fun p : VertY f n ↦ (p.2 : ℕ)) ha))
        have hvb : SimpleGraph.edgeSnd (graphXn f n) e₁ = SimpleGraph.edgeSnd (graphXn f n) e₂ :=
          Prod.ext (huv₁.symm.trans (hfst.trans huv₂))
            (Fin.ext (congrArg (fun p : VertY f n ↦ (p.2 : ℕ)) hb))
        rw [hua, hvb]
      · have hua : SimpleGraph.edgeFst (graphXn f n) e₁ = SimpleGraph.edgeSnd (graphXn f n) e₂ :=
          Prod.ext (hfst.trans huv₂) (Fin.ext (congrArg (fun p : VertY f n ↦ (p.2 : ℕ)) ha))
        have hvb : SimpleGraph.edgeSnd (graphXn f n) e₁ = SimpleGraph.edgeFst (graphXn f n) e₂ :=
          Prod.ext (huv₁.symm.trans hfst) (Fin.ext (congrArg (fun p : VertY f n ↦ (p.2 : ℕ)) hb))
        rw [hua, hvb, Sym2.eq_swap]
    calc ({e : (graphXn f n).edgeSet |
            e' ∈ ((collapseWiring f n hpos).edgeWalk e).edges}).encard
        = ((fun e : (graphXn f n).edgeSet ↦ (SimpleGraph.edgeFst (graphXn f n) e).1) ''
            {e : (graphXn f n).edgeSet |
              e' ∈ ((collapseWiring f n hpos).edgeWalk e).edges}).encard :=
          (hinj.encard_image).symm
      _ ≤ (Set.univ : Set (Fin (f n))).encard := Set.encard_le_encard (Set.subset_univ _)
      _ = (f n : ℕ∞) := by simp

private lemma collapseWiring_volume_le (f : ℕ+ → ℕ) (n : ℕ+) (hpos : 0 < f n) :
    (collapseWiring f n hpos).volume ≤ twoExpTower (2 * (n : ℕ)) * f n + 1 := by
  classical
  let colMap : Fin (twoExpTower (2 * (n : ℕ)) * f n + 1) → VertY f n := fun j ↦
    (⟨0, hpos⟩, ⟨(j : ℕ), collapse_bound_lt j.isLt⟩)
  have hsub : (collapseWiring f n hpos).imageVerts ⊆ Set.range colMap := by
    intro w hw
    rcases SimpleGraph.Wiring.mem_imageVerts_iff.mp hw with ⟨v, rfl⟩ | ⟨e, he⟩
    · exact ⟨v.2, rfl⟩
    · dsimp only [collapseWiring] at he
      split_ifs at he with h2
      · simp only [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil,
          List.mem_singleton] at he
        subst he
        exact ⟨(SimpleGraph.edgeFst (graphXn f n) e).2, rfl⟩
      · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact ⟨(SimpleGraph.edgeFst (graphXn f n) e).2, rfl⟩
        · exact ⟨(SimpleGraph.edgeSnd (graphXn f n) e).2, rfl⟩
  rw [SimpleGraph.Wiring.volume_def]
  calc (collapseWiring f n hpos).imageVerts.ncard
      ≤ (Set.range colMap).ncard := Set.ncard_le_ncard hsub (Set.finite_range colMap)
    _ = (colMap '' (Set.univ : Set (Fin (twoExpTower (2 * (n : ℕ)) * f n + 1)))).ncard := by
        simp
    _ ≤ (Set.univ : Set (Fin (twoExpTower (2 * (n : ℕ)) * f n + 1))).ncard :=
        Set.ncard_image_le Set.finite_univ
    _ = twoExpTower (2 * (n : ℕ)) * f n + 1 := by simp

private def residueShift (L_X L_Y r j : ℕ) : ℕ :=
  if j % L_X < r then (j / L_X) * L_Y + j % L_X
  else (j / L_X + 1) * L_Y - (L_X - j % L_X)

private lemma residueShift_lt {w L_X L_Y r j : ℕ} (hLX : 0 < L_X) (hL_le : L_X ≤ L_Y)
    (hj : j < L_X * w + 1) (hres : j % L_X ≠ r) :
    residueShift L_X L_Y r j < L_Y * w + 1 := by
  have hdiv : L_X * (j / L_X) + j % L_X = j := Nat.div_add_mod j L_X
  have ht : j % L_X < L_X := Nat.mod_lt j hLX
  have hs_le : j / L_X ≤ w := by
    by_contra hgt
    have hs1 : w + 1 ≤ j / L_X := Nat.lt_of_not_ge hgt
    have hmul : L_X * (w + 1) ≤ L_X * (j / L_X) := Nat.mul_le_mul_left L_X hs1
    rw [mul_add, mul_one] at hmul
    omega
  have hs_eq : j / L_X = w → j % L_X = 0 := by
    intro hsw
    rw [hsw] at hdiv
    omega
  dsimp only [residueShift]
  split_ifs with hlt
  · rcases eq_or_lt_of_le hs_le with hsw | hslt
    · rw [hsw, hs_eq hsw, add_zero, mul_comm w L_Y]
      exact Nat.lt_succ_self _
    · have ht_lt : j % L_X < L_Y := lt_of_lt_of_le ht hL_le
      have hmul : (j / L_X + 1) * L_Y ≤ w * L_Y := Nat.mul_le_mul_right L_Y hslt
      rw [add_mul, one_mul] at hmul
      rw [mul_comm L_Y w]
      omega
  · have hr_lt : r < j % L_X := lt_of_le_of_ne (Nat.le_of_not_lt hlt) hres.symm
    have ht_pos : 0 < j % L_X := Nat.lt_of_le_of_lt (Nat.zero_le r) hr_lt
    have hs_lt : j / L_X < w := lt_of_le_of_ne hs_le fun hsw ↦ absurd (hs_eq hsw) ht_pos.ne'
    have hmul : (j / L_X + 1) * L_Y ≤ w * L_Y := Nat.mul_le_mul_right L_Y hs_lt
    have hsub_pos : 0 < L_X - j % L_X := Nat.sub_pos_of_lt ht
    have hsub_le : L_X - j % L_X ≤ (j / L_X + 1) * L_Y := by
      have h1 : L_X - j % L_X ≤ L_X := Nat.sub_le _ _
      have h2 : L_Y ≤ (j / L_X + 1) * L_Y := Nat.le_mul_of_pos_left L_Y (Nat.succ_pos _)
      omega
    rw [mul_comm L_Y w]
    omega

private lemma residueShift_div_mod {L_X L_Y r j : ℕ} (hLX : 2 ≤ L_X) (hLY : L_Y = L_X * L_X) :
    residueShift L_X L_Y r j / L_Y = j / L_X ∧
      (j % L_X < r → residueShift L_X L_Y r j % L_Y = j % L_X) ∧
      (r ≤ j % L_X → residueShift L_X L_Y r j % L_Y = L_Y - L_X + j % L_X ∧
        L_X ≤ L_Y - L_X + j % L_X) := by
  have hLX_pos : 0 < L_X := by omega
  have hLY_pos : 0 < L_Y := by rw [hLY]; exact Nat.mul_pos hLX_pos hLX_pos
  have h2LX_le : 2 * L_X ≤ L_Y := by
    rw [hLY]
    exact Nat.mul_le_mul_right L_X hLX
  have ht : j % L_X < L_X := Nat.mod_lt j hLX_pos
  have hLX_le : L_X ≤ L_Y := by omega
  dsimp only [residueShift]
  split_ifs with hlt
  · have ht_lt : j % L_X < L_Y := lt_of_lt_of_le ht hLX_le
    have hdiv : ((j / L_X) * L_Y + j % L_X) / L_Y = j / L_X := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hLY_pos, Nat.div_eq_of_lt ht_lt, zero_add]
    have hmod : ((j / L_X) * L_Y + j % L_X) % L_Y = j % L_X := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht_lt]
    exact ⟨hdiv, fun _ ↦ hmod, fun hge ↦ absurd hge (not_le_of_gt hlt)⟩
  · have hrew : (j / L_X + 1) * L_Y - (L_X - j % L_X) =
        (j / L_X) * L_Y + (L_Y - L_X + j % L_X) := by
      rw [add_mul, one_mul]
      omega
    have hu_lt : L_Y - L_X + j % L_X < L_Y := by omega
    have hu_ge : L_X ≤ L_Y - L_X + j % L_X := by omega
    rw [hrew]
    have hdiv : ((j / L_X) * L_Y + (L_Y - L_X + j % L_X)) / L_Y = j / L_X := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hLY_pos, Nat.div_eq_of_lt hu_lt, zero_add]
    have hmod : ((j / L_X) * L_Y + (L_Y - L_X + j % L_X)) % L_Y = L_Y - L_X + j % L_X := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu_lt]
    exact ⟨hdiv, fun h ↦ absurd h hlt, fun _ ↦ ⟨hmod, hu_ge⟩⟩

private lemma residueShift_injOn {L_X L_Y r : ℕ} (hLX : 2 ≤ L_X) (hLY : L_Y = L_X * L_X)
    {j₁ j₂ : ℕ} (h : residueShift L_X L_Y r j₁ = residueShift L_X L_Y r j₂) : j₁ = j₂ := by
  have hLX_pos : 0 < L_X := by omega
  obtain ⟨hd₁, hlt₁, hge₁⟩ := residueShift_div_mod (r := r) (j := j₁) hLX hLY
  obtain ⟨hd₂, hlt₂, hge₂⟩ := residueShift_div_mod (r := r) (j := j₂) hLX hLY
  have hdiv : j₁ / L_X = j₂ / L_X := hd₁.symm.trans ((congrArg (· / L_Y) h).trans hd₂)
  have hmod_Y : residueShift L_X L_Y r j₁ % L_Y = residueShift L_X L_Y r j₂ % L_Y :=
    congrArg (· % L_Y) h
  have ht₁ : j₁ % L_X < L_X := Nat.mod_lt j₁ hLX_pos
  have ht₂ : j₂ % L_X < L_X := Nat.mod_lt j₂ hLX_pos
  have hmod : j₁ % L_X = j₂ % L_X := by
    by_cases c₁ : j₁ % L_X < r <;> by_cases c₂ : j₂ % L_X < r
    · exact (hlt₁ c₁).symm.trans (hmod_Y.trans (hlt₂ c₂))
    · obtain ⟨hm₂, _⟩ := hge₂ (Nat.le_of_not_lt c₂)
      rw [hlt₁ c₁, hm₂] at hmod_Y
      omega
    · obtain ⟨hm₁, _⟩ := hge₁ (Nat.le_of_not_lt c₁)
      rw [hm₁, hlt₂ c₂] at hmod_Y
      omega
    · obtain ⟨hm₁, _⟩ := hge₁ (Nat.le_of_not_lt c₁)
      obtain ⟨hm₂, _⟩ := hge₂ (Nat.le_of_not_lt c₂)
      rw [hm₁, hm₂] at hmod_Y
      omega
  rw [← Nat.div_add_mod j₁ L_X, ← Nat.div_add_mod j₂ L_X, hdiv, hmod]

private lemma residueShift_dvd {L_X L_Y r j : ℕ} (hr : 0 < r) (hdvd : L_X ∣ j) :
    L_Y ∣ residueShift L_X L_Y r j := by
  have hmod : j % L_X = 0 := Nat.mod_eq_zero_of_dvd hdvd
  dsimp only [residueShift]
  simp only [hmod, hr, ↓reduceIte, add_zero]
  exact dvd_mul_left L_Y (j / L_X)

private lemma residueShift_succ {L_X L_Y r j : ℕ} (hLX : 2 ≤ L_X) (hLY : L_Y = L_X * L_X)
    (hr : r < L_X) (hj : j % L_X ≠ r) (hj1 : (j + 1) % L_X ≠ r) :
    residueShift L_X L_Y r (j + 1) = residueShift L_X L_Y r j + 1 := by
  have hLX_pos : 0 < L_X := by omega
  have hLY_pos : 0 < L_Y := by rw [hLY]; exact Nat.mul_pos hLX_pos hLX_pos
  have hLX_le : L_X ≤ L_Y := by rw [hLY]; exact Nat.le_mul_of_pos_right L_X hLX_pos
  have hdiv_eq : j = (j / L_X) * L_X + j % L_X := by
    rw [mul_comm]
    exact (Nat.div_add_mod j L_X).symm
  have ht : j % L_X < L_X := Nat.mod_lt j hLX_pos
  by_cases hwrap : j % L_X + 1 < L_X
  · have hdiv1 : (j + 1) / L_X = j / L_X := by
      have h1 : j + 1 = (j % L_X + 1) + (j / L_X) * L_X := by omega
      rw [h1, Nat.add_mul_div_right _ _ hLX_pos, Nat.div_eq_of_lt hwrap, zero_add]
    have hmod1 : (j + 1) % L_X = j % L_X + 1 := by
      have h1 : j + 1 = (j % L_X + 1) + (j / L_X) * L_X := by omega
      rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hwrap]
    dsimp only [residueShift]
    rw [hdiv1, hmod1]
    by_cases h1 : j % L_X + 1 < r
    · have h2 : j % L_X < r := by omega
      simp only [h1, h2, ↓reduceIte]
      omega
    · have hgt : r < j % L_X := by omega
      have h2 : ¬ j % L_X < r := by omega
      simp only [h1, h2, ↓reduceIte]
      have hsub1 : L_X - (j % L_X + 1) ≤ (j / L_X + 1) * L_Y := by
        have ha : L_X - (j % L_X + 1) ≤ L_X := Nat.sub_le _ _
        have hb : L_Y ≤ (j / L_X + 1) * L_Y := Nat.le_mul_of_pos_left L_Y (Nat.succ_pos _)
        omega
      have hsub2 : L_X - j % L_X ≤ (j / L_X + 1) * L_Y := by
        have ha : L_X - j % L_X ≤ L_X := Nat.sub_le _ _
        have hb : L_Y ≤ (j / L_X + 1) * L_Y := Nat.le_mul_of_pos_left L_Y (Nat.succ_pos _)
        omega
      omega
  · have htop : j % L_X + 1 = L_X := by omega
    have h1 : j + 1 = (j / L_X + 1) * L_X := by
      rw [add_mul, one_mul]
      omega
    have hdiv1 : (j + 1) / L_X = j / L_X + 1 := by
      rw [h1, Nat.mul_div_cancel _ hLX_pos]
    have hmod1 : (j + 1) % L_X = 0 := by
      rw [h1, Nat.mul_mod_left]
    have hr_pos : 0 < r := by
      rw [hmod1] at hj1
      exact Nat.pos_of_ne_zero hj1.symm
    have hj_gt : r < j % L_X := by omega
    have hnot : ¬ j % L_X < r := not_lt_of_gt hj_gt
    dsimp only [residueShift]
    simp only [hdiv1, hmod1, hr_pos, hnot, ↓reduceIte]
    have hsub : L_X - j % L_X = 1 := by omega
    have hpos_prod : 1 ≤ (j / L_X + 1) * L_Y := Nat.mul_pos (Nat.succ_pos _) hLY_pos
    rw [hsub]
    omega

private lemma exists_one_wiring_of_ncard_lt_twoExpTower {f : ℕ+ → ℕ} {m : ℕ+}
    (H : (graphXn f m).Subgraph) (hlt : H.verts.ncard < twoExpTower (2 * (m : ℕ))) :
    ∃ g : SimpleGraph.Wiring H.coe (graphYn f m), g.IsCoarse 1 ∧ g.volume ≤ H.verts.ncard := by
  classical
  have : Fintype H.verts := Fintype.ofFinite H.verts
  let L_X := twoExpTower (2 * (m : ℕ))
  let L_Y := twoExpTower (2 * (m : ℕ) + 1)
  have hLX_2 : 2 ≤ L_X := two_le_twoExpTower (2 * (m : ℕ))
  have hLX_pos : 0 < L_X := twoExpTower_pos (2 * (m : ℕ))
  have hLY_eq : L_Y = L_X * L_X := twoExpTower_succ (2 * (m : ℕ))
  have hLX_le : L_X ≤ L_Y := by rw [hLY_eq]; exact Nat.le_mul_of_pos_right L_X hLX_pos
  have hcard : Fintype.card H.verts < L_X := by
    rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  let res : H.verts → Fin L_X := fun v ↦ ⟨(v.1.2 : ℕ) % L_X, Nat.mod_lt _ hLX_pos⟩
  have hex_r : ∃ r : Fin L_X, ∀ v : H.verts, res v ≠ r := by
    by_contra hall
    push Not at hall
    have hle := Fintype.card_le_of_surjective res hall
    rw [Fintype.card_fin] at hle
    omega
  obtain ⟨r, hr⟩ := hex_r
  have havoid : ∀ v : H.verts, (v.1.2 : ℕ) % L_X ≠ (r : ℕ) :=
    fun v hv ↦ hr v (Fin.ext hv)
  let φ : H.coe →g graphYn f m := {
    toFun := fun v ↦ (v.1.1,
      ⟨residueShift L_X L_Y (r : ℕ) (v.1.2 : ℕ),
        residueShift_lt hLX_pos hLX_le v.1.2.isLt (havoid v)⟩)
    map_rel' := by
      have hrel : ∀ (a b : VertX f m), (graphXn f m).Adj a b →
          (a.2 : ℕ) % L_X ≠ (r : ℕ) → (b.2 : ℕ) % L_X ≠ (r : ℕ) →
          ∀ (ha : residueShift L_X L_Y (r : ℕ) (a.2 : ℕ) < L_Y * f m + 1)
            (hb : residueShift L_X L_Y (r : ℕ) (b.2 : ℕ) < L_Y * f m + 1),
          (graphYn f m).Adj
            (a.1, ⟨residueShift L_X L_Y (r : ℕ) (a.2 : ℕ), ha⟩)
            (b.1, ⟨residueShift L_X L_Y (r : ℕ) (b.2 : ℕ), hb⟩) := by
        intro a b hadj ha_av hb_av ha hb
        rw [graphXn_def, subdividedGridGraph_adj] at hadj
        rw [graphYn_def, subdividedGridGraph_adj]
        rcases hadj with ⟨hi, hj⟩ | ⟨hj, hdvd, hi⟩
        · refine Or.inl ⟨hi, ?_⟩
          rcases hj with h1 | h1
          · left
            dsimp
            rw [← h1] at hb_av ⊢
            exact (residueShift_succ hLX_2 hLY_eq r.isLt ha_av hb_av).symm
          · right
            dsimp
            rw [← h1] at ha_av ⊢
            exact (residueShift_succ hLX_2 hLY_eq r.isLt hb_av ha_av).symm
        · have hr_pos : 0 < (r : ℕ) := by
            have hmod0 : (a.2 : ℕ) % L_X = 0 := Nat.mod_eq_zero_of_dvd hdvd
            rw [hmod0] at ha_av
            exact Nat.pos_of_ne_zero ha_av.symm
          refine Or.inr ⟨Fin.ext (by dsimp; rw [hj]), residueShift_dvd hr_pos hdvd, hi⟩
      intro u v huv
      exact hrel u.1 v.1 (H.adj_sub huv) (havoid u) (havoid v) _ _
  }
  have hφ_inj : Function.Injective φ := by
    intro u v heq
    have h1 : u.1.1 = v.1.1 := congrArg (fun p : VertY f m ↦ p.1) heq
    have h2 : residueShift L_X L_Y (r : ℕ) (u.1.2 : ℕ) =
        residueShift L_X L_Y (r : ℕ) (v.1.2 : ℕ) :=
      congrArg (fun p : VertY f m ↦ (p.2 : ℕ)) heq
    exact Subtype.ext (Prod.ext h1 (Fin.ext (residueShift_injOn hLX_2 hLY_eq h2)))
  refine ⟨wiringOfHom φ, wiringOfHom_isCoarse_one hφ_inj, ?_⟩
  have hvol := wiringOfHom_volume_le φ
  rwa [Nat.card_coe_set_eq] at hvol

end CollapseAndResidue

/-! ### 4. Section 4 Upper Bounds and Finiteness of `wiringProfile` -/

section UpperBounds

private lemma sum_filter_le_add_gt (S : Finset ℕ+) (n₀ : ℕ+) (v : ℕ+ → ℕ) :
    ∑ m ∈ S, v m = ∑ m ∈ S.filter (· ≤ n₀), v m + ∑ m ∈ S.filter (n₀ < ·), v m := by
  have hpart : S = S.filter (· ≤ n₀) ∪ S.filter (n₀ < ·) := by
    ext m
    simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hm ↦ (le_or_gt m n₀).imp (fun h ↦ ⟨hm, h⟩) (fun h ↦ ⟨hm, h⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint (S.filter (· ≤ n₀)) (S.filter (n₀ < ·)) :=
    Finset.disjoint_left.mpr fun m h1 h2 ↦
      not_le_of_gt (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  conv_lhs => rw [hpart, Finset.sum_union hdisj]

private lemma sum_filter_lt_add_eq (S : Finset ℕ+) (n₀ : ℕ+) (v : ℕ+ → ℕ) :
    ∑ m ∈ S.filter (· ≤ n₀), v m =
      ∑ m ∈ S.filter (· < n₀), v m + ∑ m ∈ S.filter (· = n₀), v m := by
  have hpart : S.filter (· ≤ n₀) = S.filter (· < n₀) ∪ S.filter (· = n₀) := by
    ext m
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hm, hle⟩
      exact (lt_or_eq_of_le hle).imp (fun h ↦ ⟨hm, h⟩) (fun h ↦ ⟨hm, h⟩)
    · rintro (⟨hm, h⟩ | ⟨hm, h⟩)
      · exact ⟨hm, h.le⟩
      · exact ⟨hm, h.le⟩
  have hdisj : Disjoint (S.filter (· < n₀)) (S.filter (· = n₀)) :=
    Finset.disjoint_left.mpr fun m h1 h2 ↦
      (Finset.mem_filter.mp h1).2.ne (Finset.mem_filter.mp h2).2
  conv_lhs => rw [hpart, Finset.sum_union hdisj]

/-- Every finite subgraph `H` of `graphX f` with `H.verts.ncard < twoExpTower (2 * n + 2)` (for a
parameter function `f` and `2 ≤ f n`) admits a coarse `f n`-wiring into `graphY f` of volume at
most `volX f n + H.verts.ncard`. -/
theorem exists_coarse_wiring_of_ncard_lt_twoExpTower_succ {f : ℕ+ → ℕ} (hf : IsParamFunc f)
    {n : ℕ+} (hfn : 2 ≤ f n) (H : (graphX f).Subgraph) (hfin : H.verts.Finite)
    (hlt_succ : H.verts.ncard < twoExpTower (2 * (n : ℕ) + 2)) :
    ∃ g : SimpleGraph.Wiring H.coe (graphY f),
      g.IsCoarse (f n) ∧ g.volume ≤ volX f n + H.verts.ncard := by
  classical
  have hn : n ≠ 1 := hf.two_le_iff_ne_one.mp hfn
  have hcomp_gt : ∀ m : ℕ+, n < m →
      ∃ g_m : SimpleGraph.Wiring (sliceSubgraph f H m).coe (graphYn f m),
        g_m.IsCoarse 1 ∧ g_m.volume ≤ (sliceSubgraph f H m).verts.ncard := by
    intro m hnm
    have hm_le_H : (sliceSubgraph f H m).verts.ncard ≤ H.verts.ncard := by
      have h1 := sum_ncard_sliceSubgraph_le f H hfin {m}
      simpa using h1
    have hmn_nat : (n : ℕ) + 1 ≤ (m : ℕ) := hnm
    have hmon : twoExpTower (2 * (n : ℕ) + 2) ≤ twoExpTower (2 * (m : ℕ)) :=
      twoExpTower_mono (by omega)
    have hlt : (sliceSubgraph f H m).verts.ncard < twoExpTower (2 * (m : ℕ)) :=
      lt_of_le_of_lt hm_le_H (lt_of_lt_of_le hlt_succ hmon)
    exact exists_one_wiring_of_ncard_lt_twoExpTower (sliceSubgraph f H m) hlt
  let g_m : ∀ m : ℕ+, SimpleGraph.Wiring (sliceSubgraph f H m).coe (graphYn f m) := fun m ↦
    if hlt : m < n then
      wiringPrecompHom (sliceSubgraph f H m).hom (subdivisionWiring f m)
    else if heq : m = n then
      wiringPrecompHom (sliceSubgraph f H m).hom (collapseWiring f m (hf.pos m))
    else
      (hcomp_gt m (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq))).choose
  have hg_coarse : ∀ m : ℕ+, (g_m m).IsCoarse (f n) := by
    intro m
    dsimp only [g_m]
    split_ifs with hlt heq
    · exact (wiringPrecompHom_isCoarse SimpleGraph.Subgraph.hom_injective
        (subdivisionWiring_isCoarse_one f m)).mono (hf.one_le n)
    · subst heq
      exact wiringPrecompHom_isCoarse SimpleGraph.Subgraph.hom_injective
        (collapseWiring_isCoarse f m (hf.pos m))
    · exact (hcomp_gt m (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq))).choose_spec.1.mono
        (hf.one_le n)
  let g := assembleSigmaWiring f H g_m
  refine ⟨g, assembleSigmaWiring_isCoarse hg_coarse, ?_⟩
  let S := activeFinset f H hfin
  have hsum_lt : ∑ m ∈ S.filter (· < n), (g_m m).volume ≤ twoExpTower (2 * (n : ℕ)) := by
    have hterm : ∀ m ∈ S.filter (· < n), (g_m m).volume ≤ volY f m := by
      intro m hm
      have hlt : m < n := (Finset.mem_filter.mp hm).2
      dsimp only [g_m]
      split_ifs
      exact (wiringPrecompHom_volume_le (sliceSubgraph f H m).hom (subdivisionWiring f m)
        (subdivisionWiring f m).imageVerts_finite).trans (subdivisionWiring_volume_le f m)
    exact (Finset.sum_le_sum hterm).trans
      (sum_volY_le_twoExpTower hf hn (S.filter (· < n)) fun m hm ↦ (Finset.mem_filter.mp hm).2)
  have hsum_eq : ∑ m ∈ S.filter (· = n), (g_m m).volume ≤ twoExpTower (2 * (n : ℕ)) * f n + 1 := by
    have hsub_singleton : S.filter (· = n) ⊆ {n} := fun m hm ↦
      Finset.mem_singleton.mpr (Finset.mem_filter.mp hm).2
    have hn_le : (g_m n).volume ≤ twoExpTower (2 * (n : ℕ)) * f n + 1 := by
      dsimp only [g_m]
      split_ifs with hlt heq
      · exact absurd hlt (lt_irrefl n)
      · exact (wiringPrecompHom_volume_le (sliceSubgraph f H n).hom
          (collapseWiring f n (hf.pos n))
          (collapseWiring f n (hf.pos n)).imageVerts_finite).trans
          (collapseWiring_volume_le f n (hf.pos n))
      · exact absurd rfl heq
    calc ∑ m ∈ S.filter (· = n), (g_m m).volume
        ≤ ∑ m ∈ ({n} : Finset ℕ+), (g_m m).volume :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_singleton fun _ _ _ ↦ Nat.zero_le _
      _ = (g_m n).volume := Finset.sum_singleton _ _
      _ ≤ twoExpTower (2 * (n : ℕ)) * f n + 1 := hn_le
  have hsum_gt : ∑ m ∈ S.filter (n < ·), (g_m m).volume ≤ H.verts.ncard := by
    have hterm : ∀ m ∈ S.filter (n < ·), (g_m m).volume ≤ (sliceSubgraph f H m).verts.ncard := by
      intro m hm
      have hgt : n < m := (Finset.mem_filter.mp hm).2
      dsimp only [g_m]
      split_ifs with hlt heq
      · exact absurd hlt (not_lt_of_gt hgt)
      · exact absurd heq hgt.ne'
      · exact (hcomp_gt m hgt).choose_spec.2
    exact (Finset.sum_le_sum hterm).trans (sum_ncard_sliceSubgraph_le f H hfin (S.filter (n < ·)))
  have hsum_le_volX :
      twoExpTower (2 * (n : ℕ)) + (twoExpTower (2 * (n : ℕ)) * f n + 1) ≤ volX f n := by
    rw [volX_def]
    have hf2 : f n + 1 ≤ f n * f n := by nlinarith
    have hmul : twoExpTower (2 * (n : ℕ)) * (f n + 1) ≤
        twoExpTower (2 * (n : ℕ)) * (f n * f n) :=
      Nat.mul_le_mul_left _ hf2
    have h1 : twoExpTower (2 * (n : ℕ)) + (twoExpTower (2 * (n : ℕ)) * f n + 1) =
        twoExpTower (2 * (n : ℕ)) * (f n + 1) + 1 := by ring
    have h2 : twoExpTower (2 * (n : ℕ)) * (f n * f n) + f n =
        (twoExpTower (2 * (n : ℕ)) * f n + 1) * f n := by ring
    omega
  have hvol := assembleSigmaWiring_volume_le f H hfin g_m
  change g.volume ≤ ∑ m ∈ S, (g_m m).volume at hvol
  rw [sum_filter_le_add_gt S n, sum_filter_lt_add_eq S n] at hvol
  have htot : (∑ m ∈ S.filter (· < n), (g_m m).volume + ∑ m ∈ S.filter (· = n), (g_m m).volume) +
      ∑ m ∈ S.filter (n < ·), (g_m m).volume ≤
      (twoExpTower (2 * (n : ℕ)) + (twoExpTower (2 * (n : ℕ)) * f n + 1)) + H.verts.ncard :=
    Nat.add_le_add (Nat.add_le_add hsum_lt hsum_eq) hsum_gt
  omega

/-- Every finite subgraph `H` of `graphX f` with `H.verts.ncard ≤ volX f n` (for a parameter
function `f` and `2 ≤ f n`) admits a coarse `f n`-wiring into `graphY f` of volume at most
`2 * volX f n`. -/
theorem exists_coarse_wiring_of_ncard_le_volX {f : ℕ+ → ℕ} (hf : IsParamFunc f) {n : ℕ+}
    (hfn : 2 ≤ f n) (H : (graphX f).Subgraph) (hfin : H.verts.Finite)
    (hcard : H.verts.ncard ≤ volX f n) :
    ∃ g : SimpleGraph.Wiring H.coe (graphY f), g.IsCoarse (f n) ∧ g.volume ≤ 2 * volX f n := by
  have hn1 : n < n + 1 := show (n : ℕ) < (n : ℕ) + 1 from Nat.lt_succ_self _
  have hlt : H.verts.ncard < twoExpTower (2 * (n : ℕ) + 2) := by
    have h1 : volX f n < twoExpTower (2 * ((n + 1 : ℕ+) : ℕ)) := volX_lt_twoExpTower_of_lt hf hn1
    have heq : 2 * ((n + 1 : ℕ+) : ℕ) = 2 * (n : ℕ) + 2 := by change 2 * ((n : ℕ) + 1) = _; ring
    exact lt_of_le_of_lt hcard (heq ▸ h1)
  obtain ⟨g, hg_c, hg_vol⟩ := exists_coarse_wiring_of_ncard_lt_twoExpTower_succ hf hfn H hfin hlt
  exact ⟨g, hg_c, by omega⟩

/-- Variant of `exists_coarse_wiring_of_ncard_le_volX` taking `n ≠ 1` in place of `2 ≤ f n`. -/
theorem exists_coarse_wiring_of_ncard_le_volX_of_ne_one {f : ℕ+ → ℕ} (hf : IsParamFunc f)
    {n : ℕ+} (hn : n ≠ 1) (H : (graphX f).Subgraph) (hfin : H.verts.Finite)
    (hcard : H.verts.ncard ≤ volX f n) :
    ∃ g : SimpleGraph.Wiring H.coe (graphY f), g.IsCoarse (f n) ∧ g.volume ≤ 2 * volX f n :=
  exists_coarse_wiring_of_ncard_le_volX hf (hf.two_le_of_ne_one hn) H hfin hcard

/-- For a parameter function `f`, `2 ≤ f n`, and any `M < twoExpTower (2 * n + 2)`, the `f n`-wiring
profile of `graphX f` into `graphY f` at `M` is at most `volX f n + M`. -/
theorem wiringProfile_apply_le_add_of_lt_twoExpTower_succ {f : ℕ+ → ℕ} (hf : IsParamFunc f)
    {n : ℕ+} (hfn : 2 ≤ f n) {M : ℕ} (hM : M < twoExpTower (2 * (n : ℕ) + 2)) :
    SimpleGraph.wiringProfile (f n) (graphX f) (graphY f) M ≤
      ((volX f n + M : ℕ) : ℕ∞) := by
  refine iSup_le fun H ↦ iSup_le fun hfin ↦ iSup_le fun hcard ↦ ?_
  obtain ⟨g, hg_c, hg_vol⟩ :=
    exists_coarse_wiring_of_ncard_lt_twoExpTower_succ hf hfn H hfin (lt_of_le_of_lt hcard hM)
  have : Finite H.verts := hfin.to_subtype
  calc SimpleGraph.minWiringVolume (f n) H.coe (graphY f)
      ≤ g.evolume := iInf₂_le g hg_c
    _ = (g.volume : ℕ∞) := g.evolume_eq_volume
    _ ≤ ((volX f n + M : ℕ) : ℕ∞) := Nat.cast_le.mpr (by omega)

/-- For a parameter function `f` and `2 ≤ f n`, the `f n`-wiring profile of `graphX f` into
`graphY f` at `volX f n` is at most `2 * volX f n`. -/
theorem wiringProfile_apply_volX_le {f : ℕ+ → ℕ} (hf : IsParamFunc f) {n : ℕ+} (hfn : 2 ≤ f n) :
    SimpleGraph.wiringProfile (f n) (graphX f) (graphY f) (volX f n) ≤
      ((2 * volX f n : ℕ) : ℕ∞) := by
  have hn1 : n < n + 1 := show (n : ℕ) < (n : ℕ) + 1 from Nat.lt_succ_self _
  have hlt : volX f n < twoExpTower (2 * (n : ℕ) + 2) := by
    have h1 : volX f n < twoExpTower (2 * ((n + 1 : ℕ+) : ℕ)) := volX_lt_twoExpTower_of_lt hf hn1
    have heq : 2 * ((n + 1 : ℕ+) : ℕ) = 2 * (n : ℕ) + 2 := by change 2 * ((n : ℕ) + 1) = _; ring
    exact heq ▸ h1
  have h := wiringProfile_apply_le_add_of_lt_twoExpTower_succ hf hfn hlt
  have htwo : volX f n + volX f n = 2 * volX f n := (two_mul _).symm
  rwa [htwo] at h

/-- Variant of `wiringProfile_apply_volX_le` taking `n ≠ 1` in place of `2 ≤ f n`. -/
theorem wiringProfile_apply_volX_le_of_ne_one {f : ℕ+ → ℕ} (hf : IsParamFunc f) {n : ℕ+}
    (hn : n ≠ 1) :
    SimpleGraph.wiringProfile (f n) (graphX f) (graphY f) (volX f n) ≤
      ((2 * volX f n : ℕ) : ℕ∞) :=
  wiringProfile_apply_volX_le hf (hf.two_le_of_ne_one hn)

/-- For every parameter function `f`, every `k ≥ 1`, and every `N : ℕ`, the coarse `k`-wiring
profile `SimpleGraph.wiringProfile k (graphX f) (graphY f) N` is finite (`≠ ⊤`). -/
theorem wiringProfile_graphX_graphY_ne_top {f : ℕ+ → ℕ} (hf : IsParamFunc f) {k : ℕ}
    (hk : 1 ≤ k) (N : ℕ) :
    SimpleGraph.wiringProfile k (graphX f) (graphY f) N ≠ ⊤ := by
  classical
  let n₀ : ℕ+ := ⟨N + 1, by positivity⟩
  let M : ℕ := (∑ m ∈ Finset.Icc (1 : ℕ+) n₀, volY f m) + N
  have hN_le_volX : N ≤ volX f n₀ := by
    have hsq : (n₀ : ℕ) ^ 2 < twoExpTower (2 * (n₀ : ℕ)) := sq_lt_twoExpTower_two_mul n₀.pos
    have hfn₀ : 1 ≤ f n₀ := hf.one_le n₀
    have hn₀ : (n₀ : ℕ) = N + 1 := rfl
    have h1 : N + 1 ≤ (n₀ : ℕ) ^ 2 := by rw [hn₀]; nlinarith
    have h2 : N + 1 < twoExpTower (2 * (n₀ : ℕ)) := lt_of_le_of_lt h1 hsq
    have h3 : twoExpTower (2 * (n₀ : ℕ)) ≤
        (twoExpTower (2 * (n₀ : ℕ)) * f n₀ + 1) * f n₀ := by
      have hprod : twoExpTower (2 * (n₀ : ℕ)) * 1 * 1 ≤
          twoExpTower (2 * (n₀ : ℕ)) * f n₀ * f n₀ :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hfn₀) hfn₀
      have hring : (twoExpTower (2 * (n₀ : ℕ)) * f n₀ + 1) * f n₀ =
          twoExpTower (2 * (n₀ : ℕ)) * f n₀ * f n₀ + f n₀ := by ring
      omega
    rw [volX_def]
    omega
  have hprof_le : SimpleGraph.wiringProfile k (graphX f) (graphY f) N ≤ (M : ℕ∞) := by
    refine iSup_le fun H ↦ iSup_le fun hfin ↦ iSup_le fun hcard ↦ ?_
    have hcomp_gt : ∀ m : ℕ+, n₀ < m →
        ∃ g_m : SimpleGraph.Wiring (sliceSubgraph f H m).coe (graphYn f m),
          g_m.IsCoarse 1 ∧ g_m.volume ≤ (sliceSubgraph f H m).verts.ncard := by
      intro m hm
      have hm_le_H : (sliceSubgraph f H m).verts.ncard ≤ H.verts.ncard := by
        have h1 := sum_ncard_sliceSubgraph_le f H hfin {m}
        simpa using h1
      have hlt : (sliceSubgraph f H m).verts.ncard < twoExpTower (2 * (m : ℕ)) :=
        lt_of_le_of_lt (hm_le_H.trans (hcard.trans hN_le_volX)) (volX_lt_twoExpTower_of_lt hf hm)
      exact exists_one_wiring_of_ncard_lt_twoExpTower (sliceSubgraph f H m) hlt
    let g_m : ∀ m : ℕ+, SimpleGraph.Wiring (sliceSubgraph f H m).coe (graphYn f m) := fun m ↦
      if hle : m ≤ n₀ then
        wiringPrecompHom (sliceSubgraph f H m).hom (subdivisionWiring f m)
      else
        (hcomp_gt m (lt_of_not_ge hle)).choose
    have hg_coarse : ∀ m : ℕ+, (g_m m).IsCoarse k := by
      intro m
      dsimp only [g_m]
      split_ifs with hle
      · exact (wiringPrecompHom_isCoarse SimpleGraph.Subgraph.hom_injective
          (subdivisionWiring_isCoarse_one f m)).mono hk
      · exact (hcomp_gt m (lt_of_not_ge hle)).choose_spec.1.mono hk
    let g := assembleSigmaWiring f H g_m
    let S := activeFinset f H hfin
    have hsum_le : ∑ m ∈ S.filter (· ≤ n₀), (g_m m).volume ≤
        ∑ m ∈ Finset.Icc (1 : ℕ+) n₀, volY f m := by
      have hsub_Icc : S.filter (· ≤ n₀) ⊆ Finset.Icc (1 : ℕ+) n₀ := fun m hm ↦
        Finset.mem_Icc.mpr ⟨show (1 : ℕ+) ≤ m from m.pos, (Finset.mem_filter.mp hm).2⟩
      have hterm : ∀ m ∈ S.filter (· ≤ n₀), (g_m m).volume ≤ volY f m := by
        intro m hm
        have hmn : m ≤ n₀ := (Finset.mem_filter.mp hm).2
        dsimp only [g_m]
        split_ifs
        exact (wiringPrecompHom_volume_le (sliceSubgraph f H m).hom (subdivisionWiring f m)
          (subdivisionWiring f m).imageVerts_finite).trans (subdivisionWiring_volume_le f m)
      exact (Finset.sum_le_sum hterm).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc fun _ _ _ ↦ Nat.zero_le _)
    have hsum_gt : ∑ m ∈ S.filter (n₀ < ·), (g_m m).volume ≤ N := by
      have hterm : ∀ m ∈ S.filter (n₀ < ·),
          (g_m m).volume ≤ (sliceSubgraph f H m).verts.ncard := by
        intro m hm
        have hmn : n₀ < m := (Finset.mem_filter.mp hm).2
        dsimp only [g_m]
        split_ifs with hle
        · exact absurd hle (not_le_of_gt hmn)
        · exact (hcomp_gt m hmn).choose_spec.2
      exact (Finset.sum_le_sum hterm).trans
        ((sum_ncard_sliceSubgraph_le f H hfin (S.filter (n₀ < ·))).trans hcard)
    have hvol : g.volume ≤ M := by
      have h1 := assembleSigmaWiring_volume_le f H hfin g_m
      change g.volume ≤ ∑ m ∈ S, (g_m m).volume at h1
      rw [sum_filter_le_add_gt S n₀] at h1
      have htot := Nat.add_le_add hsum_le hsum_gt
      exact h1.trans htot
    have : Finite H.verts := hfin.to_subtype
    calc SimpleGraph.minWiringVolume k H.coe (graphY f)
        ≤ g.evolume := iInf₂_le g (assembleSigmaWiring_isCoarse hg_coarse)
      _ = (g.volume : ℕ∞) := g.evolume_eq_volume
      _ ≤ (M : ℕ∞) := Nat.cast_le.mpr hvol
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top M) hprof_le

/-- Extraction of a natural-number value for `SimpleGraph.wiringProfile k (graphX f) (graphY f) N`
whenever `f` is a parameter function and `k ≥ 1`. -/
theorem exists_wiringProfile_graphX_graphY_eq_natCast {f : ℕ+ → ℕ} (hf : IsParamFunc f) {k : ℕ}
    (hk : 1 ≤ k) (N : ℕ) :
    ∃ m : ℕ, SimpleGraph.wiringProfile k (graphX f) (graphY f) N = (m : ℕ∞) := by
  have hne := wiringProfile_graphX_graphY_ne_top hf hk N
  cases h : SimpleGraph.wiringProfile k (graphX f) (graphY f) N with
  | top => exact absurd h hne
  | coe m => exact ⟨m, rfl⟩

end UpperBounds

end Papers.arxiv_2311_08436

end
